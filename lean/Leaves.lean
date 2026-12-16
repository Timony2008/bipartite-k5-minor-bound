module

public import Minimal
public import LeanPool.K5MinorFreeChoosability.Wagner.WagnerV8Core
public import LeanPool.K5MinorFreeChoosability.Planar.Examples

@[expose] public section

namespace Dai604
open LeanPool.K5MinorFreeChoosability
open SimpleGraph Finset
variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

theorem planarExclusion (m : Minimal G) (sub : G ≤ H) (plan : IsPlanar H) : False := by
  classical
  let M : MinorModel H G :=
    { branch := fun v => {v}
      branch_nonempty := fun _ => singleton_nonempty _
      branch_connected := fun v => by
        rw [← connSet_iff_induce_connected]
        simpa using connSet_singleton H v
      branch_disjoint := fun a b ne => by simpa using ne
      branch_adjacent := fun a b e => ⟨a,by simp,b,by simp,sub e⟩ }
  obtain ⟨P⟩ := isPlanar_of_minorModel plan M
  have h0 := P.eulerDefect_eq_zero
  have ha := card_dart_eq_two_mul G
  have he := card_edgeSet_eq_cycleCount G
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at he
  have hv := cycleCount_eq_card_nonisolated P.isRotationSystem
  have hv' : cycleCount P.rot ≤ Fintype.card V := by
    rw [hv,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨c⟩ := m.eligible.2.1
  have side : ∀ u v, G.Adj u v → decide (c u = 0) ≠ decide (c v = 0) := by
    intro u v adj
    have := c.valid adj
    by_cases h : c u = 0 <;> by_cases k : c v = 0 <;> simp [h,k] <;> omega
  have hd : ∀ v, 2 ≤ Nat.card {u // G.Adj v u} := by
    intro v
    change 2 ≤ Nat.card (G.neighborSet v)
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
    exact le_trans (by decide) (m.degree v)
  have hφ : 4 * cycleCount (P.rot * dartSymm G) ≤ Nat.card G.Dart :=
    mul_numClasses_le _ 4 fun d =>
      four_le_card_face P.isRotationSystem hd _ side d
  have ho := m.order
  have hv0 : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hv0
  obtain ⟨b,e⟩ := (G.degree_pos_iff_exists_adj a).mp (by have := m.degree a; omega)
  have hne : Nonempty G.Dart := ⟨⟨(a,b),e⟩⟩
  have hk := one_le_numComponents P.rot (dartSymm G)
  have bad := m.ge
  unfold eulerDefect at h0
  omega

theorem wagnerExclusion (m : Minimal G) (sub : G ≤ H)
    (hw : IsWagnerPiece H univ) : False := by
  classical
  obtain ⟨f,hi,_,hs,ha⟩ := hw
  have onto : Function.Surjective f := fun v => hs v (mem_univ v)
  let e := Equiv.ofBijective f ⟨hi,onto⟩
  have he : ∀ i j, G.Adj (e i) (e j) → wagnerGraph.Adj i j :=
    fun i j a => ha i j (sub a)
  have bound : ∀ v, G.degree v ≤ 3 := by
    intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    let g : G.neighborSet (e i) → wagnerGraph.neighborSet i := fun w =>
      ⟨e.symm w.val, he i _ (by rw [e.apply_symm_apply]; exact w.property)⟩
    have hin : Function.Injective g := fun x y eq =>
      Subtype.ext (e.symm.injective (congrArg Subtype.val eq))
    have h := Fintype.card_le_of_injective g hin
    rw [card_neighborSet_eq_degree,card_neighborSet_eq_degree] at h
    exact h.trans ((by decide : ∀ j, wagnerGraph.degree j ≤ 3) i)
  have cnt := sum_le_sum (s := univ) (fun v _ => bound v)
  rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul] at cnt
  have hn := m.order
  have bad := m.ge
  omega

#print axioms planarExclusion
#print axioms wagnerExclusion
end Dai604
