module

public import Patch

@[expose] public section

/-! Consequences of the smaller-graph constructions in the triangle case. -/
namespace Dai604
open SimpleGraph Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the equality graph, every neighbour of a degree-three vertex has degree six. -/
theorem saturated (iso : Nonempty (G ≃g K36)) {x y : V}
    (hx : G.degree x = 3) (h : G.Adj x y) : G.degree y = 6 := by
  obtain ⟨f⟩ := iso
  have known : ∀ x y, K36.degree x = 3 → K36.Adj x y → K36.degree y = 6 := by
    intro a b
    cases a with
    | inl i =>
      have t : ∀ i, K36.degree (Sum.inl i) = 6 := by decide
      rw [t]; omega
    | inr i =>
      cases b with
      | inl j =>
        have t : ∀ j, K36.degree (Sum.inl j) = 6 := by decide
        exact fun _ _ => t j
      | inr j => simp [K36,completeBipartiteGraph_adj]
  rw [← f.degree_eq y]
  exact known (f x) (f y) ((f.degree_eq x).trans hx) (f.toHom.map_rel h)

/-- Data of the two possible contractions. When the new vertex has degree
three, one neighbour lost an edge because six original edges had only
three distinct endpoints. -/
def Reduction (n m l : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (F : SimpleGraph U) (_ : DecidableRel F.Adj),
    Eligible F ∧ Fintype.card U + 6 = n ∧ F.edgeFinset.card + 18 = m + l ∧
    (l = 3 → ∃ x y, F.degree x = 3 ∧ F.Adj x y ∧ F.degree y < 6)

def Identification (n m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (F : SimpleGraph U) (_ : DecidableRel F.Adj),
    Eligible F ∧ Fintype.card U + 8 = n ∧ F.edgeFinset.card + 18 = m

theorem noContraction (h : Minimal G) {l : ℕ} (hl : 3 ≤ l)
    (c : Reduction (Fintype.card V) G.edgeFinset.card l) : False := by
  obtain ⟨U,fu,F,d,hf,hn,he,hx⟩ := c
  obtain ⟨b,t⟩ := h.smaller F (by omega) hf
  have bad := h.ge
  obtain ⟨x,y,deg,a,lt⟩ := hx (by omega)
  have := saturated (t.mp (by omega)) deg a
  omega

theorem noIdentification (h : Minimal G)
    (c : Identification (Fintype.card V) G.edgeFinset.card) : False := by
  obtain ⟨U,fu,F,d,hf,hn,he⟩ := c
  have b := (h.smaller F (by omega) hf).1
  have bad := h.ge
  omega

/-- The possibilities before invoking minimality. -/
def TriangleCases (n m x : ℕ) : Prop :=
  (∃ (U : Type) (_ : Fintype U) (F : SimpleGraph U) (_ : DecidableRel F.Adj),
    Eligible F ∧ Fintype.card U + 7 = n ∧ m ≤ F.edgeFinset.card + 17) ∨
  ∃ l : ℕ, 2 ≤ l ∧ l ≤ 6 ∧
  (3 ≤ l → Reduction n m l) ∧
  (l = 2 → (x = 3 → m ≤ 20) ∧ (4 ≤ x → Identification n m))

#print axioms noContraction
#print axioms noIdentification
end Dai604
