module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! A rank-free version of the projected rim argument.
Each edge meets at most two singleton parts. Each rim uses a column
not used in any later piece. Within a piece a column occurs at most twice. -/
open Finset
namespace Dai604

variable {R E S : Type} [DecidableEq E] [DecidableEq S]

theorem projectedCount (rows : Finset R) (edges : Finset E) (singles : Finset S)
    (piece : R → ℕ) (rim : R → Finset E) (ends : E → Finset S)
    (two : ∀ e ∈ edges, (ends e).card ≤ 2)
    (cover : ∀ s ∈ singles, ∃ e ∈ edges, s ∈ ends e)
    (inside : ∀ r ∈ rows, rim r ⊆ edges)
    (paired : ∀ r ∈ rows, ∀ e ∈ rim r, ∀ s ∈ ends e,
      ∃ f ∈ rim r, f ≠ e ∧ s ∈ ends f)
    (privateEdge : ∀ r ∈ rows, ∃ e ∈ rim r,
      ∀ r' ∈ rows, e ∈ rim r' → piece r' ≤ piece r)
    (faces : ∀ p e, (rows.filter (fun r => piece r = p ∧ e ∈ rim r)).card ≤ 2) :
    singles.card + rows.card ≤ 2 * edges.card := by
  classical
  induction edges using Finset.strongInductionOn generalizing rows with
  | _ edges ih =>
    by_cases hn : rows.Nonempty
    · obtain ⟨r,hr,first⟩ := exists_min_image rows piece hn
      obtain ⟨e,he,last⟩ := privateEdge r hr
      have hem := inside r hr he
      let rest := rows.filter (fun a => e ∉ rim a)
      have sub : rest ⊆ rows := filter_subset _ _
      have few : (rows.filter (fun a => e ∈ rim a)).card ≤ 2 := by
        apply le_trans _ (faces (piece r) e)
        apply card_le_card
        intro a ha
        obtain ⟨h1,h2⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨h1, le_antisymm (last a h1 h2) (first a h1),h2⟩
      have cnt : rows.card ≤ rest.card + 2 := by
        have t := card_filter_add_card_filter_not (s := rows) (fun a => e ∈ rim a)
        unfold rest
        omega
      have keep : ∀ s ∈ singles, ∃ f ∈ edges.erase e, s ∈ ends f := by
        intro s hs
        obtain ⟨f,hf,hfs⟩ := cover s hs
        by_cases eq : f = e
        · subst f
          obtain ⟨g,hg,hne,hgs⟩ := paired r hr e he s hfs
          exact ⟨g,mem_erase.mpr ⟨hne, inside r hr hg⟩,hgs⟩
        exact ⟨f, mem_erase.mpr ⟨eq,hf⟩,hfs⟩
      have nextIn : ∀ a ∈ rest, rim a ⊆ edges.erase e := by
        intro a ha f hf
        exact mem_erase.mpr ⟨fun h => (mem_filter.mp ha).2 (h ▸ hf), inside a (sub ha) hf⟩
      have nextPriv : ∀ a ∈ rest, ∃ f ∈ rim a, ∀ b ∈ rest, f ∈ rim b → piece b ≤ piece a := by
        intro a ha
        obtain ⟨f,hf,h⟩ := privateEdge a (sub ha)
        exact ⟨f,hf,fun b hb => h b (sub hb)⟩
      have recBound := ih (edges.erase e) (erase_ssubset hem) rest
        (fun a ha => two a (mem_erase.mp ha).2) keep nextIn
        (fun a ha => paired a (sub ha)) nextPriv
        (fun p f => le_trans (card_le_card (filter_subset_filter _ sub)) (faces p f))
      have t := card_erase_add_one hem
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.add_zero]
      calc
        _ ≤ (edges.biUnion ends).card := card_le_card fun s hs => mem_biUnion.mpr (cover s hs)
        _ ≤ ∑ e ∈ edges, (ends e).card := card_biUnion_le
        _ ≤ ∑ _e ∈ edges, 2 := sum_le_sum two
        _ = _ := by simp [Nat.mul_comm]

#print axioms projectedCount
end Dai604
