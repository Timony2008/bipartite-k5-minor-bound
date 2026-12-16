module

public import LeanPool.K5MinorFreeChoosability.Wagner.WagnerV8Core

@[expose] public section
namespace Dai604
open LeanPool.K5MinorFreeChoosability
open SimpleGraph Finset
open Equiv Equiv.Perm

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {A B S : Finset V}

/-- Maximality stated on the restriction to the current piece. -/
def Tight (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ H.Adj u v →
    ¬ K5MinorFree (restrict (addEdgeGraph H u v) ↑S)

omit [DecidableEq V] in theorem Tight.root [Fintype V] (m : IsMaxK5Free H univ) : Tight H univ := by
  intro u hu v hv ne missing h
  apply m.2.2 u hu v hv ne missing
  exact CliqueMinorFree.anti h (fun {a b} e => ⟨e,mem_univ a,mem_univ b⟩)

theorem Tight.left [Finite V] (m : Tight H (A ∪ B)) (hb : K5Decomp H B)
    (cl : ∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → H.Adj u v)
    (nc : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) :
    Tight H A := by
  intro u hu v hv ne missing h
  have notBoth (a : u ∈ B) (b : v ∈ B) :=
    missing (cl u (mem_inter.mpr ⟨hu,a⟩) v (mem_inter.mpr ⟨hv,b⟩) ne)
  apply m u (mem_union_left _ hu) v (mem_union_left _ hv) ne missing
  refine k5MinorFree_restrict_union (fun a ha b hb' hn => Or.inl (cl a ha b hb' hn)) ?_ h ?_
  · intro a ha na b bb nb e
    rcases e with old|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact nc a ha na b bb nb old
    · exact nb hv
    · exact nb hu
  · apply CliqueMinorFree.anti (k5MinorFree_of_k5Decomp hb)
    rintro a b ⟨old|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,ha,hb'⟩
    · exact ⟨old,ha,hb'⟩
    · exact (notBoth ha hb').elim
    · exact (notBoth hb' ha).elim

omit [DecidableEq V] in theorem Tight.rim [Finite V] (m : Tight H S) (P : PlaneMap (restrict H ↑S))
    (d : (restrict H ↑S).Dart) (ne : d.snd ≠ (P.rot d).snd) :
    H.Adj d.snd (P.rot d).snd := by
  by_contra missing
  have a : d.snd ∈ S := d.adj.2.2
  have b : (P.rot d).snd ∈ S := (P.rot d).adj.2.2
  let L := restrict (addEdgeGraph H d.snd (P.rot d).snd) (↑S)
  have hadj : ∀ x y, L.Adj x y ↔ (restrict H ↑S).Adj x y ∨
        (x = d.snd ∧ y = (P.rot d).snd) ∨ (x = (P.rot d).snd ∧ y = d.snd) := by
    intro x y
    constructor
    · rintro ⟨h,hx,hy⟩
      rcases (addEdgeGraph_adj ne x y).mp h with h|h
      · exact .inl ⟨h,hx,hy⟩
      exact .inr h
    · rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨Or.inl h.1,h.2⟩
      · exact ⟨(addEdgeGraph_adj ne _ _).mpr (.inr (.inl ⟨rfl,rfl⟩)),a,b⟩
      · exact ⟨(addEdgeGraph_adj ne _ _).mpr (.inr (.inr ⟨rfl,rfl⟩)),b,a⟩
  have hf : SameCycle P.facePerm d.symm (P.rot (P.rot d).symm) := by
    refine ⟨2, ?_⟩
    rw [zpow_two, Perm.mul_apply, PlaneMap.facePerm_apply, PlaneMap.facePerm_apply,
      SimpleGraph.Dart.symm_symm]
  obtain ⟨Q,_⟩ := exists_planeMap_addEdge P hadj (fun e => missing e.1)
    d.symm (P.rot (P.rot d).symm) rfl (P.isRotationSystem.fst_apply _) hf
  exact m _ a _ b ne missing (cliqueMinorFree_five_of_isPlanar ⟨Q⟩)

inductive RimDecomp (H : SimpleGraph V) : Finset V → Prop
  | planar {S : Finset V} (P : PlaneMap (restrict H ↑S))
      (around : ∀ d : (restrict H ↑S).Dart, d.snd ≠ (P.rot d).snd →
        H.Adj d.snd (P.rot d).snd) : RimDecomp H S
  | wagner {S : Finset V} : IsWagnerPiece H S → RimDecomp H S
  | glue {A B : Finset V} : ¬ A ⊆ B → ¬ B ⊆ A → (A ∩ B).card ≤ 3 →
      (∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → H.Adj u v) →
      (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) →
      RimDecomp H A → RimDecomp H B → RimDecomp H (A ∪ B)

theorem withRims [Finite V] (h : K5Decomp H S) (m : Tight H S) : RimDecomp H S := by
  induction h with
  | planar hp =>
    obtain ⟨P⟩ := hp
    exact .planar P (m.rim P)
  | wagner hw => exact .wagner hw
  | @glue A B a b k cl nc da db ia ib =>
    have mr : Tight H (B ∪ A) := by rwa [union_comm]
    exact .glue a b k cl nc (ia (m.left db cl nc))
      (ib (mr.left da (by rwa [inter_comm]) (fun u hu hv v ha hb e =>
        nc v ha hb u hu hv e.symm)))

#print axioms withRims
end Dai604
