module

public import Projection
public import Reductions
public import Small
public import Diamond

@[expose] public section

namespace Dai604
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A group of triangles and its attached centres. -/
structure Group (V : Type) where
  A : Finset V
  W : Finset V
  internal : Finset (Sym2 V)

/-- Exceptional configurations still requiring graph-theoretic justification.
The exterior always means the complement of A ∪ W. -/
structure Exceptions (G H : SimpleGraph V) [DecidableRel G.Adj] (b : Group V) : Prop where
  mono : Monochrome G b.A
  diamond : b.A.card = 4 → b.internal.card = 5 →
    Fintype.card V - (b.A.card+b.W.card) = 0 →
    DiamondIn H b.A
  bowtie : b.A.card = 5 → b.internal.card = 6 →
    Fintype.card V - (b.A.card+b.W.card) = 0 → ∀ w ∈ b.W, G.degree w ≤ 3
  triangleLarge : let x := Fintype.card V - (b.A.card+b.W.card)
                  b.A.card = 3 → b.W.card = 4 → 3 ≤ x →
                    TriangleCases (Fintype.card V) G.edgeFinset.card x

omit [DecidableRel H.Adj] in theorem group_bound (m : Minimal G) (sub : G ≤ H) (free : LeanPool.K5MinorFreeChoosability.K5MinorFree H) (b : Group V) (p : Patch G b.A b.W)
    (h : Growth b.A.card b.internal.card) (e : Exceptions G H b) :
    b.A.card + b.W.card ≤ 2*b.internal.card := by
  have c := p.exterior m
  have card := card_le_univ (b.A ∪ b.W)
  rw [card_union_of_disjoint p.disjoint] at card
  have bad := m.ge
  refine localBound (x := Fintype.card V - (b.A.card+b.W.card)) (m := G.edgeFinset.card)
    ⟨h,p.capacity m,by omega,c.2,c.1,?_,?_,?_,?_⟩
  · exact fun a f x => p.diamond m e.mono a x (diamondUnique free sub p a (e.diamond a f x))
  · exact fun a f x => p.bowtie m e.mono x (e.bowtie a f x)
  · intro a x
    have hlarge := p.largeExterior m e.mono a
    omega

  intro h3 h4
  by_contra hh
  rcases e.triangleLarge h3 h4 (by omega) with ⟨U,fu,F,d,hf,hn,he⟩ | ⟨l,lo,hi,hc,h2⟩
  · have sm := (m.smaller F (by omega) hf).1
    omega
  by_cases ge : 3 ≤ l
  · exact noContraction m ge (hc ge)
  obtain ⟨hs,hl⟩ := h2 (by omega)
  apply noIdentification m
  apply hl
  omega

/-- Interface between the decomposition and the final counting argument.
Only coverage, not disjointness, is required on the vertex side. -/
structure Frame (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] where
  groups : Finset (Group V)
  singles : Finset V
  rows : Finset V
  discarded : Finset V
  cross : Finset (Sym2 V)
  piece : V → ℕ
  rim : V → Finset (Sym2 V)
  deficit : ℕ
  slack : H.edgeFinset.card + deficit + 6 ≤ 3*Fintype.card V
  discard : discarded.card ≤ 2*deficit
  cover : ∀ v, (∃ b ∈ groups, v ∈ b.A ∨ v ∈ b.W) ∨
    v ∈ singles ∨ v ∈ rows ∨ v ∈ discarded
  patch : ∀ b ∈ groups, Patch G b.A b.W
  growth : ∀ b ∈ groups, Growth b.A.card b.internal.card
  disj : (groups : Set (Group V)).PairwiseDisjoint Group.internal
  separate : Disjoint (groups.biUnion Group.internal) cross
  newEdges : groups.biUnion Group.internal ∪ cross ⊆ H.edgeFinset \ G.edgeFinset
  incident : ∀ s ∈ singles, ∃ e ∈ cross, s ∈ e
  inside : ∀ r ∈ rows, rim r ⊆ cross
  paired : ∀ r ∈ rows, ∀ e ∈ rim r, ∀ s ∈ singles, s ∈ e →
    ∃ f ∈ rim r, f ≠ e ∧ s ∈ f
  trail : ∀ r ∈ rows, 1 < (rim r).card
  separator : ∀ r ∈ rows, ∀ e ∈ rim r, ∀ f ∈ rim r,
    (∃ a ∈ rows, piece r < piece a ∧ e ∈ rim a) →
    (∃ a ∈ rows, piece r < piece a ∧ f ∈ rim a) → e = f
  faces : ∀ p e, (rows.filter (fun r => piece r = p ∧ e ∈ rim r)).card ≤ 2

theorem Frame.count (L : Frame G H) : L.singles.card + L.rows.card ≤ 2*L.cross.card := by
  classical
  let ends := fun e : Sym2 V => L.singles.filter (fun s => s ∈ e)
  apply projectedCount L.rows L.cross L.singles L.piece L.rim ends _ _ L.inside _ _ L.faces
  · intro e _
    induction e using Sym2.inductionOn with
    | _ a b =>
      apply le_trans _ (card_le_two (a := a) (b := b))
      exact card_le_card (fun s hs => by simpa using (mem_filter.mp hs).2)
  · intro s hs
    obtain ⟨e,he,he'⟩ := L.incident s hs
    exact ⟨e,he,mem_filter.mpr ⟨hs,he'⟩⟩
  · intro r hr e he s hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    obtain ⟨f,hf,ne,h⟩ := L.paired r hr e he s a b
    exact ⟨f,hf,ne,mem_filter.mpr ⟨a,h⟩⟩
  · intro r hr
    obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp (L.trail r hr)
    by_contra h
    push Not at h
    obtain ⟨a,ha,h1,h2⟩ := h e he
    obtain ⟨b,hb,h3,h4⟩ := h f hf
    exact ne (L.separator r hr e he f hf ⟨a,ha,h2,h1⟩ ⟨b,hb,h4,h3⟩)

theorem Frame.contradiction (L : Frame G H) (m : Minimal G) (sub : G ≤ H)
    (free : LeanPool.K5MinorFreeChoosability.K5MinorFree H) (ex : ∀ b ∈ L.groups, Exceptions G H b) : False := by
  classical
  let parts := L.groups.biUnion (fun b => b.A ∪ b.W)
  have v : univ ⊆ ((parts ∪ L.singles) ∪ L.rows) ∪ L.discarded := by
    intro x _
    simp only [mem_union,parts,mem_biUnion]
    rcases L.cover x with h|h|h|h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h
  have v1 := card_le_card v
  rw [card_univ] at v1
  have v2 := card_union_le (parts ∪ L.singles ∪ L.rows) L.discarded
  have v3 := card_union_le (parts ∪ L.singles) L.rows
  have v4 := card_union_le parts L.singles
  have g : parts.card ≤ 2*(L.groups.biUnion Group.internal).card := by
    rw [card_biUnion L.disj, Finset.mul_sum]
    apply le_trans card_biUnion_le
    exact sum_le_sum fun b hb => le_trans (card_union_le _ _)
      (group_bound m sub free b (L.patch b hb) (L.growth b hb) (ex b hb))
  have e := card_le_card L.newEdges
  rw [card_union_of_disjoint L.separate] at e
  have e' := card_sdiff_add_card_eq_card (edgeFinset_mono sub)
  have hc := L.count
  have d := L.discard
  have a := L.slack
  have bad := m.ge
  omega

#print axioms Frame.contradiction
end Dai604
