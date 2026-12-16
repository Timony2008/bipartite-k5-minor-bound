module

public import Graphs
public import Arithmetic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace Dai604
open SimpleGraph Finset
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem HasK5.map (h : HasK5 G) (f : G ↪g H) : HasK5 H := by
  classical
  obtain ⟨B,hn,hc,hd,ha⟩ := h
  refine ⟨fun i => (B i).image f,fun i => (hn i).image f,?_,?_,?_⟩
  · intro i
    let lift : (G.induce (B i : Set V)) →g (H.induce (↑((B i).image f) : Set W)) :=
      { toFun := fun x => ⟨f x.val, mem_image_of_mem f x.property⟩
        map_rel' := fun {a b} hab => f.toHom.map_rel hab }
    apply Connected.map lift _ (hc i)
    intro y
    obtain ⟨x,hx,eq⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩, Subtype.ext eq⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    obtain ⟨y,hy,e⟩ := mem_image.mp h2
    exact Finset.disjoint_left.mp (hd i j hij) hx (f.injective e ▸ hy)
  · intro i j hij
    obtain ⟨x,hx,y,hy,hxy⟩ := ha i j hij
    exact ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f hy,f.toHom.map_rel hxy⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem eligible_sub [Fintype W] [DecidableRel H.Adj] (h : Eligible G)
    (f : H ↪g G) (size : 3 ≤ Fintype.card W) : Eligible H := by
  refine ⟨size,Colorable.of_hom f.toHom h.2.1,?_,fun hm => h.2.2.2 (hm.map f)⟩
  intro v
  apply le_trans _ (h.2.2.1 (f v))
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective _ (f.mapNeighborSet v).injective

def Smaller (n : ℕ) : Prop := ∀ {U : Type} [Fintype U] (F : SimpleGraph U)
  [DecidableRel F.Adj], Fintype.card U < n → Eligible F → Conclusion F

structure Minimal (F : SimpleGraph V) [DecidableRel F.Adj] : Prop where
  eligible : Eligible F
  ge : 5*Fintype.card V ≤ 2*F.edgeFinset.card+9
  except : ¬ Nonempty (F ≃g K36)
  smaller : Smaller (Fintype.card V)

theorem Minimal.order (h : Minimal G) : 8 ≤ Fintype.card V := by
  by_contra hh
  obtain ⟨a,b⟩ := base G h.eligible (by omega)
  exact h.except (b.mp (le_antisymm a h.ge))

theorem Minimal.degree (h : Minimal G) (v : V) : 3 ≤ G.degree v := by
  classical
  have n := h.order
  have nv : Fintype.card (↑({v}ᶜ : Set V)) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set]; simp
  have smaller := h.smaller (G.induce {v}ᶜ) (by omega)
    (eligible_sub h.eligible (Embedding.induce _) (by omega))
  have a := smaller.1
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at a
  have b := h.ge
  omega

theorem reduceToMinimal
    (step : ∀ {U : Type} [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj],
      Minimal F → False) : Target := by
  have ind : ∀ n, Smaller n := by
    intro n
    induction n with
    | zero => intro U _ F _ h; omega
    | succ n ih =>
      intro U _ F _ hn hg
      by_cases lt : Fintype.card U < n
      · exact ih F lt hg
      have sm : Smaller (Fintype.card U) := by rwa [show Fintype.card U = n by omega]
      have all : 5*Fintype.card U ≤ 2*F.edgeFinset.card+9 → Nonempty (F ≃g K36) := by
        intro h
        by_contra e
        exact step F ⟨hg,h,e,sm⟩
      refine ⟨?_,fun e => all e.ge, equality_of_iso F⟩
      by_contra hh
      have eq := equality_of_iso F (all (by omega))
      omega
  intro U _ F _ h
  exact ind (Fintype.card U+1) F (by omega) h

#print axioms Minimal.degree
#print axioms reduceToMinimal
end Dai604
