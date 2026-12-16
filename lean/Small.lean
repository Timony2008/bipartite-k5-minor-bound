module

public import Patch

@[expose] public section

namespace Dai604
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A W : Finset V}

def Monochrome (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ c : G.Coloring (Fin 2), ∃ k, ∀ a ∈ A, c a = k

theorem Patch.bipartition (p : Patch G A W) (m : Minimal G) (mono : Monochrome G A)
    (small : Fintype.card V - (A.card+W.card) ≤ 2) :
    G.IsBipartiteWith ↑A ↑(Aᶜ : Finset V) := by
  obtain ⟨c,k,h⟩ := mono
  have outside : ∀ v ∉ A, c v ≠ k := by
    intro v hv eq
    have hn : G.neighborFinset v ⊆ (A ∪ W)ᶜ := by
      intro u hu
      have e := (G.mem_neighborFinset v u).mp hu
      apply mem_compl.mpr
      intro mem
      rcases mem_union.mp mem with a|w
      · exact c.valid e (eq.trans (h u a).symm)
      exact hv (p.confined u w v e.symm)
    have a := card_le_card hn
    rw [card_compl,card_union_of_disjoint p.disjoint,card_neighborFinset_eq_degree] at a
    have d := m.degree v
    omega
  constructor
  · exact disjoint_coe.mpr disjoint_compl_right
  · intro u v e
    have ne := c.valid e
    simp only [mem_coe,mem_compl]
    by_cases hu : u ∈ A
    · exact .inl ⟨hu,fun hv => ne ((h u hu).trans (h v hv).symm)⟩
    right
    refine ⟨hu,?_⟩
    by_contra hv
    have a := outside u hu
    have b := outside v hv
    omega

theorem Patch.largeExterior (p : Patch G A W) (m : Minimal G) (mono : Monochrome G A)
    (ha : A.card = 3) : 3 ≤ Fintype.card V - (A.card+W.card) := by
  by_contra small
  have h := p.bipartition m mono (by omega)
  have complete : ∀ v ∉ A, G.neighborFinset v = A := by
    intro v hv
    apply eq_of_subset_of_card_le
    · intro u hu
      exact h.symm.mem_of_mem_adj (mem_compl.mpr hv) ((G.mem_neighborFinset v u).mp hu)
    rw [card_neighborFinset_eq_degree,ha]
    exact m.degree v
  have em : G.edgeFinset.card = (Fintype.card V - 3)*3 := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges h.symm]
    calc
      _ = ∑ _v ∈ Aᶜ, 3 := by
        apply sum_congr rfl
        intro v hv
        rw [← card_neighborFinset_eq_degree,complete v (mem_compl.mp hv),ha]
      _ = _ := by simp [card_compl, ha]
  have en : G.edgeFinset.card ≤ 18 := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges h]
    apply le_trans (b := ∑ _v ∈ A, 6)
    · exact sum_le_sum (fun v _ => m.eligible.2.2.1 v)
    simp [ha]
  have hn := m.order
  have bad := m.ge
  have order : Fintype.card V = 9 := by omega
  let P := fun a => a ∈ A
  have lc : Fintype.card {a // P a} = 3 := by simpa [P] using ha
  have rc : Fintype.card {a // ¬ P a} = 6 := by
    rw [Fintype.card_subtype_compl,order,lc]
  let f := (Equiv.sumCompl P).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq lc) (Fintype.equivFinOfCardEq rc))
  apply m.except
  refine ⟨⟨f,?_⟩⟩
  intro u v
  have cross : G.Adj u v ↔ (P u ∧ ¬ P v) ∨ (¬ P u ∧ P v) := by
    constructor
    · intro e
      simpa only [mem_coe,mem_compl] using h.mem_of_adj e
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ((G.mem_neighborFinset v u).mp (by rw [complete v b];exact a)).symm
      exact (G.mem_neighborFinset u v).mp (by rw [complete u a];exact b)
  rw [cross]
  by_cases hu : P u <;> by_cases hv : P v <;>
    simp [f,K36,completeBipartiteGraph_adj,hu,hv]

/-- With no exterior, the edge count is the degree sum on W. -/
theorem Patch.noExterior (p : Patch G A W) (m : Minimal G) (mono : Monochrome G A)
    (small : Fintype.card V - (A.card+W.card) = 0) :
    G.edgeFinset.card = ∑ w ∈ W, G.degree w := by
  have h := p.bipartition m mono (by omega)
  have eq : W = Aᶜ := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact mem_compl.mpr fun ha => Finset.disjoint_left.mp p.disjoint ha hw
    rw [card_compl]
    omega
  rw [eq,isBipartiteWith_sum_degrees_eq_card_edges h.symm]

theorem Patch.diamond (p : Patch G A W) (m : Minimal G) (mono : Monochrome G A)
    (ha : A.card = 4) (small : Fintype.card V - (A.card+W.card) = 0)
    (unique : (W.filter (fun w => G.degree w = 4)).card ≤ 1) :
    G.edgeFinset.card ≤ 3*W.card+1 := by
  rw [p.noExterior m mono small]
  calc
    _ ≤ ∑ w ∈ W, (3 + if G.degree w = 4 then 1 else 0) := by
      apply sum_le_sum
      intro w hw
      have sub : G.neighborFinset w ⊆ A := fun v hv =>
        p.confined w hw v ((G.mem_neighborFinset w v).mp hv)
      have le := card_le_card sub
      rw [card_neighborFinset_eq_degree,ha] at le
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one]
      rw [Nat.mul_comm W.card]
      omega

theorem Patch.bowtie (p : Patch G A W) (m : Minimal G) (mono : Monochrome G A)
    (small : Fintype.card V - (A.card+W.card) = 0)
    (bounded : ∀ w ∈ W, G.degree w ≤ 3) : G.edgeFinset.card ≤ 3*W.card := by
  rw [p.noExterior m mono small]
  apply le_trans (sum_le_sum bounded)
  simp [Nat.mul_comm]
#print axioms Patch.largeExterior
end Dai604
