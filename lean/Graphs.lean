module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Dai604
open SimpleGraph Finset
variable {V : Type}

/-- The branch-set definition, in the specialization to a complete target. -/
def HasK5 (G : SimpleGraph V) : Prop :=
  ∃ B : Fin 5 → Finset V,
    (∀ i, (B i).Nonempty) ∧
    (∀ i, (G.induce (↑(B i) : Set V)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

abbrev K36 := completeBipartiteGraph (Fin 3) (Fin 6)

instance : DecidableRel K36.Adj := fun v w => by
  unfold K36
  rw [completeBipartiteGraph_adj]
  infer_instance

theorem K36_free : ¬ HasK5 K36 := by
  classical
  rintro ⟨B, _, _, hd, ha⟩
  let T := univ.filter (fun i => ∃ x : Fin 3, Sum.inl x ∈ B i)
  have small : T.card ≤ 3 := by
    have ht : ∀ i : T, ∃ x : Fin 3, Sum.inl x ∈ B i.val :=
      fun i => (mem_filter.mp i.property).2
    choose f hf using ht
    have hi : Function.Injective f := by
      intro i j eq
      apply Subtype.ext
      by_contra hn
      have h := hf i
      rw [eq] at h
      exact disjoint_left.mp (hd i j hn) h (hf j)
    simpa using Fintype.card_le_of_injective f hi
  have large : 1 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp large
  obtain ⟨x,hx,y,hy,adj⟩ := ha i j ne
  cases x with
  | inl a => exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,a,hx⟩)
  | inr a =>
    cases y with
    | inl b => exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,b,hy⟩)
    | inr b => simp [K36,completeBipartiteGraph_adj] at adj

set_option maxRecDepth 6000 in
theorem K36_degrees : ∀ v, K36.degree v ≤ 6 := by decide

theorem K36_edges : K36.edgeFinset.card = 18 := by
  have hh := K36.sum_degrees_eq_twice_card_edges
  have h : ∑ v, K36.degree v = 36 := by decide
  omega

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Eligible : Prop := 3 ≤ Fintype.card V ∧ G.IsBipartite ∧
  (∀ v, G.degree v ≤ 6) ∧ ¬ HasK5 G

def Conclusion : Prop :=
  2*G.edgeFinset.card+9 ≤ 5*Fintype.card V ∧
  (2*G.edgeFinset.card+9 = 5*Fintype.card V ↔ Nonempty (G ≃g K36))

def Target : Prop := ∀ {U : Type} [Fintype U] (F : SimpleGraph U)
  [DecidableRel F.Adj], Eligible F → Conclusion F

theorem sharp : Eligible K36 ∧ Conclusion K36 := by
  refine ⟨⟨by decide, IsBipartite.completeBipartiteGraph _ _, K36_degrees, K36_free⟩, ?_⟩
  have h : 2*K36.edgeFinset.card+9 = 5*Fintype.card (Fin 3 ⊕ Fin 6) := by
    rw [K36_edges]; decide
  exact ⟨h.le, fun _ => ⟨Iso.refl⟩, fun _ => h⟩

theorem equality_of_iso (iso : Nonempty (G ≃g K36)) :
    2*G.edgeFinset.card+9 = 5*Fintype.card V := by
  obtain ⟨f⟩ := iso
  rw [f.card_eq, f.card_edgeFinset_eq, K36_edges]
  decide

theorem bipartiteBound (hb : G.IsBipartite) :
    4*G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  classical
  obtain ⟨a,b,hab⟩ := isBipartite_iff_exists_isBipartiteWith.mp hb
  let s := a.toFinset
  let t := b.toFinset
  have H : G.IsBipartiteWith ↑s ↑t := by simpa [s,t] using hab
  have hn : s.card + t.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint (disjoint_coe.mp H.disjoint)]
    exact card_le_univ _
  have he : G.edgeFinset.card ≤ s.card * t.card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges H]
    calc
      _ ≤ ∑ _v ∈ s, t.card := by
        apply sum_le_sum
        intro v hv
        rw [← card_neighborFinset_eq_degree]
        exact card_le_card fun x hx => H.mem_of_mem_adj hv ((G.mem_neighborFinset v x).mp hx)
      _ = _ := by simp
  have ht := Nat.mul_le_mul hn hn
  have aux : 4 * s.card * t.card ≤ (s.card+t.card)*(s.card+t.card) := by
    rcases le_total s.card t.card with hh | hh <;> obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hh <;> rw [hz] <;> nlinarith
  nlinarith

theorem base (h : Eligible G) (le : Fintype.card V ≤ 7) : Conclusion G := by
  have a := bipartiteBound G h.2.1
  have b := h.1
  have c : Fintype.card V * Fintype.card V + 21 ≤ 10 * Fintype.card V := by
    nlinarith
  have strict : 2*G.edgeFinset.card + 9 < 5*Fintype.card V := by omega
  exact ⟨strict.le, fun e => (strict.ne e).elim, equality_of_iso G⟩

#print axioms sharp
#print axioms base
end Dai604
