module

public import Patch
public import LeanPool.K5MinorFreeChoosability.Minor

@[expose] public section
namespace Dai604
open LeanPool.K5MinorFreeChoosability SimpleGraph Finset

abbrev Six := Fin 4 ⊕ Bool

def link : Six → Six → Prop
  | .inl i, .inl j => i ≠ j ∧ (2 ≤ i.val ∨ 2 ≤ j.val)
  | .inr _, .inr _ => False
  | _, _ => True

instance : DecidableRel link := by
  intro i j
  cases i <;> cases j <;> simp only [link] <;> infer_instance

def doubleCone : SimpleGraph Six where
  Adj := link
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel doubleCone.Adj := inferInstanceAs (DecidableRel link)

def bags (i : Fin 5) : Finset Six :=
  if h : i.val < 4 then
    if i.val = 0 then {.inr false,.inl 0} else {.inl ⟨i.val,h⟩}
  else {.inr true}

set_option maxRecDepth 6000 in
theorem doubleConeMinor : ¬ K5MinorFree doubleCone := by
  intro free
  apply free
  refine ⟨CliqueMinorModel.ofConnSet bags ?_ (by decide) (by decide)⟩
  intro i
  unfold bags
  split
  · split
    · simpa using (connSet_singleton doubleCone (.inl 0)).insert_adj
        (a := .inr false) (b := .inl 0) (by simp) (by decide)
    · simp only [coe_singleton]; exact connSet_singleton _ _
  · simp only [coe_singleton]; exact connSet_singleton _ _

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] {A W : Finset V}

def DiamondIn (H : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ f : Fin 4 → V, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
    ∀ i j, i ≠ j → 2 ≤ i.val ∨ 2 ≤ j.val → H.Adj (f i) (f j)

omit [DecidableEq V] in theorem diamondUnique (hf : K5MinorFree H) (sub : G ≤ H) (p : Patch G A W)
    (ha : A.card = 4) (d : DiamondIn H A) :
    (W.filter (fun w => G.degree w = 4)).card ≤ 1 := by
  by_contra! many
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
  obtain ⟨f,inj,mem,adj⟩ := d
  let w := fun b : Bool => if b then y else x
  have wi : Function.Injective w := by
    intro i j
    cases i <;> cases j <;> simp [w,ne,ne.symm]
  have hw : ∀ b, w b ∈ W ∧ G.degree (w b) = 4 := by
    rintro (_|_)
    · exact mem_filter.mp hx
    · exact mem_filter.mp hy
  have away : ∀ i b, f i ≠ w b := by
    intro i b e
    exact Finset.disjoint_left.mp p.disjoint (mem i) (e.symm ▸ (hw b).1)
  have full : ∀ b i, H.Adj (w b) (f i) := by
    intro b i
    have eq : G.neighborFinset (w b) = A := by
      apply eq_of_subset_of_card_le
      · exact fun a h => p.confined _ (hw b).1 a ((G.mem_neighborFinset _ _).mp h)
      rw [card_neighborFinset_eq_degree,(hw b).2,ha]
    apply sub
    exact (G.mem_neighborFinset _ _).mp (by rw [eq]; exact mem i)
  apply doubleConeMinor
  apply cliqueMinorFree_of_embedding (Sum.elim f w) _ _ hf
  · rintro (i|b) (j|c) e
    · exact congrArg Sum.inl (inj e)
    · exact (away i c e).elim
    · exact (away j b e.symm).elim
    · exact congrArg Sum.inr (wi e)
  · rintro (i|b) (j|c) e
    · change i ≠ j ∧ (2 ≤ i.val ∨ 2 ≤ j.val) at e
      exact adj i j e.1 e.2
    · exact (full c i).symm
    · exact full b j
    · exact False.elim e

#print axioms diamondUnique
end Dai604
