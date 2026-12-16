module

public import Minimal

@[expose] public section

namespace Dai604
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All neighbours of each centre in W lie in A. -/
structure Patch (G : SimpleGraph V) (A W : Finset V) : Prop where
  disjoint : Disjoint A W
  confined : ∀ v ∈ W, ∀ u, G.Adj v u → u ∈ A

variable {A W : Finset V}
theorem Patch.capacity (p : Patch G A W) (m : Minimal G) : 3*W.card ≤ 6*A.card := by
  let s := fun v => G.incidenceFinset v
  have pair : (W : Set V).PairwiseDisjoint s := by
    intro v hv u hu hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    have hv' := mem_incidenceFinset.mp he
    have hu' := mem_incidenceFinset.mp he'
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h1 := Sym2.mem_iff.mp hv'.2
      have h2 := Sym2.mem_iff.mp hu'.2
      have a := (G.mem_edgeSet).mp hv'.1
      have ha : G.Adj v u := by
        rcases h1 with rfl|rfl <;> rcases h2 with h|h <;> first
          | exact (hne h.symm).elim
          | rw [h]; exact a
          | rw [h]; exact a.symm
      exact Finset.disjoint_left.mp p.disjoint (p.confined v hv u ha) hu
  have subset : W.biUnion s ⊆ A.biUnion s := by
    intro e he
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp he
    have he' := mem_incidenceFinset.mp h
    induction e using Sym2.inductionOn with
    | _ x y =>
      have a := (G.mem_edgeSet).mp he'.1
      apply mem_biUnion.mpr
      rcases Sym2.mem_iff.mp he'.2 with rfl|rfl
      · exact ⟨y,p.confined v hv y a,mem_incidenceFinset.mpr ⟨he'.1,Sym2.mem_iff.mpr (.inr rfl)⟩⟩
      · exact ⟨x,p.confined v hv x a.symm,mem_incidenceFinset.mpr ⟨he'.1,Sym2.mem_iff.mpr (.inl rfl)⟩⟩
  calc
    _ = ∑ _v ∈ W, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ W, (s v).card := sum_le_sum fun v _ => by
      simpa only [s,card_incidenceFinset_eq_degree] using m.degree v
    _ = (W.biUnion s).card := (card_biUnion pair).symm
    _ ≤ (A.biUnion s).card := card_le_card subset
    _ ≤ ∑ v ∈ A, (s v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ A, 6 := sum_le_sum fun v _ => by
      simpa only [s,card_incidenceFinset_eq_degree] using m.eligible.2.2.1 v
    _ = _ := by simp [Nat.mul_comm]

theorem Patch.exterior (p : Patch G A W) (m : Minimal G) :
    let x := Fintype.card V - (A.card + W.card)
    (3 ≤ x → 5*(A.card+W.card) ≤ 12*A.card) ∧
    (x ≤ 2 → G.edgeFinset.card ≤ 6*A.card + (if x = 2 then 1 else 0)) := by
  classical
  let X : Set V := (↑(A ∪ W) : Set V)ᶜ
  have size : Fintype.card X = Fintype.card V - (A.card + W.card) := by
    rw [Fintype.card_compl_set, ← card_union_of_disjoint p.disjoint]; simp
  have lost : G.edgeFinset \ X.toFinset.sym2 ⊆ A.biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_sdiff.mp he
    have edge := mem_edgeFinset.mp h
    rw [mem_sym2_iff] at h'
    push Not at h'
    obtain ⟨v,hv,hvx⟩ := h'
    have mem : v ∈ A ∪ W := by simpa only [Set.mem_toFinset, X, Set.mem_compl_iff, not_not, Finset.mem_coe] using hvx
    apply mem_biUnion.mpr
    rcases mem_union.mp mem with ha|hw
    · exact ⟨v,ha,mem_incidenceFinset.mpr ⟨edge,hv⟩⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have adj := (G.mem_edgeSet).mp edge
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · exact ⟨b,p.confined v hw b adj,mem_incidenceFinset.mpr ⟨edge,Sym2.mem_iff.mpr (.inr rfl)⟩⟩
      · exact ⟨a,p.confined v hw a adj.symm,mem_incidenceFinset.mpr ⟨edge,Sym2.mem_iff.mpr (.inl rfl)⟩⟩
  have removed : (G.edgeFinset \ X.toFinset.sym2).card ≤ 6*A.card := by
    calc
      _ ≤ _ := card_le_card lost
      _ ≤ ∑ v ∈ A, (G.incidenceFinset v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ A, 6 := sum_le_sum fun v _ => by
        rw [card_incidenceFinset_eq_degree]; exact m.eligible.2.2.1 v
      _ = _ := by simp [Nat.mul_comm]
  have cnt := card_sdiff_add_card_inter G.edgeFinset X.toFinset.sym2
  rw [← map_edgeFinset_induce,card_map] at cnt
  constructor
  · intro hx
    by_cases h : A.card + W.card = 0
    · omega
    have hh := m.smaller (G.induce X) (by omega)
      (eligible_sub m.eligible (Embedding.induce X) (by omega))
    have h1 := hh.1
    have h2 := m.ge
    omega
  · intro hx
    have t := bipartiteBound (G.induce X)
      (Colorable.of_hom (Embedding.induce X).toHom m.eligible.2.1)
    have k : Fintype.card X = 0 ∨ Fintype.card X = 1 ∨ Fintype.card X = 2 := by omega
    rcases k with h|h|h <;> rw [h] at t <;> split <;> omega

#print axioms Patch.capacity
#print axioms Patch.exterior
end Dai604
