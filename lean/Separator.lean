module

public import Minimal

@[expose] public section

namespace Dai604
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A B : Finset V}

structure Separation (G : SimpleGraph V) (A B : Finset V) : Prop where
  cover : univ = A ∪ B
  left : ¬ A ⊆ B
  right : ¬ B ⊆ A
  apart : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ G.Adj a b

omit [DecidableRel G.Adj] in theorem Separation.symm (s : Separation G A B) : Separation G B A :=
  ⟨s.cover.trans (union_comm _ _),s.right,s.left,
    fun u hu hv v ha hb e => s.apart v ha hb u hu hv e.symm⟩

theorem Separation.side (s : Separation G A B) (m : Minimal G) :
    3 ≤ A.card ∧ A.card < Fintype.card V := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp s.left
  obtain ⟨y,hy,hy'⟩ := not_subset.mp s.right
  have nb : G.neighborFinset x ⊆ A := by
    intro z hz
    by_contra far
    have cov : z ∈ A ∪ B := s.cover ▸ mem_univ z
    exact s.apart x hx hx' z ((mem_union.mp cov).resolve_left far) far
      ((G.mem_neighborFinset x z).mp hz)
  have d := card_le_card nb
  rw [card_neighborFinset_eq_degree] at d
  refine ⟨(m.degree x).trans d,?_⟩
  have ht : A ⊂ univ := ⟨subset_univ _, fun h => hy' (h (mem_univ _))⟩
  simpa using card_lt_card ht

theorem Separation.edgeBound (s : Separation G A B) (m : Minimal G) :
    2*(G.edgeFinset ∩ A.sym2).card+9 ≤ 5*A.card := by
  classical
  obtain ⟨a,b⟩ := s.side m
  have aux (X : Set V) (ha : 3 ≤ Fintype.card X) (hb : Fintype.card X < Fintype.card V) :
      2*(G.edgeFinset ∩ X.toFinset.sym2).card+9 ≤ 5*Fintype.card X := by
    have h := (m.smaller (G.induce X) hb (eligible_sub m.eligible (Embedding.induce _) ha)).1
    have hh := congrArg Finset.card (map_edgeFinset_induce (G := G) (s := X))
    rw [card_map] at hh
    rwa [hh] at h
  have k := aux (A : Set V) (by simpa) (by simpa)
  simpa using k

theorem Separation.order (s : Separation G A B) (m : Minimal G) :
    2 ≤ (A ∩ B).card := by
  have incl : G.edgeFinset ⊆ (G.edgeFinset ∩ A.sym2) ∪ (G.edgeFinset ∩ B.sym2) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have edge := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      have x : a ∈ A ∪ B := s.cover ▸ mem_univ a
      have y : b ∈ A ∪ B := s.cover ▸ mem_univ b
      simp only [mem_union,mem_inter,he,true_and,mem_sym2_iff,Sym2.mem_iff]
      by_cases ha : a ∈ A
      · by_cases hb : b ∈ A
        · left; rintro v (rfl|rfl) <;> assumption
        have bB := (mem_union.mp y).resolve_left hb
        have aB : a ∈ B := by
          by_contra far
          exact s.apart a ha far b bB hb edge
        right; rintro v (rfl|rfl) <;> assumption
      have aB := (mem_union.mp x).resolve_left ha
      have bB : b ∈ B := by
        by_contra far
        exact s.apart b ((mem_union.mp y).resolve_right far) far a aB ha edge.symm
      right; rintro v (rfl|rfl) <;> assumption
  have ed := le_trans (card_le_card incl) (card_union_le _ _)
  have a := s.edgeBound m
  have b := s.symm.edgeBound m
  have v := card_union_add_card_inter A B
  rw [← s.cover,card_univ] at v
  have bad := m.ge
  omega
#print axioms Separation.order
end Dai604
