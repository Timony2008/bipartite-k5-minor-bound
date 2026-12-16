module

public import Counting
public import Rims
public import Leaves
public import Separator
public import LeanPool.K5MinorFreeChoosability.Wagner.WagnerV8Core

@[expose] public section

/-! Connecting the branch-set statement to Juan Pablo Traverso Gianini's
Wagner theorem. The only remaining premise of conditional604 is displayed
explicitly as a proposition in this file. -/
namespace Dai604
open LeanPool.K5MinorFreeChoosability
open Finset SimpleGraph

variable {V : Type} {G H : SimpleGraph V}

theorem agrees (G : SimpleGraph V) : K5MinorFree G ↔ ¬ HasK5 G := by
  constructor
  · rintro hf ⟨B,hn,hc,hd,ha⟩
    exact hf ⟨⟨B,hn,hc,hd,ha⟩⟩
  · rintro hf ⟨M⟩
    exact hf ⟨M.branch,M.branch_nonempty,M.branch_connected,M.branch_disjoint,M.branch_adjacent⟩

variable [Fintype V] [DecidableEq V]

theorem maximalDecomp (hm : IsMaxK5Free H univ) : K5Decomp H univ := by
  obtain ⟨L,sub,dec⟩ := exists_k5Decomp_wagner H hm.2.1
  have hL : K5MinorFree L :=
    (k5MinorFree_iff_exists_k5Decomp_wagner L).mpr ⟨L,le_rfl,dec⟩
  have le : L ≤ H := by
    intro x y h
    by_contra missing
    apply hm.2.2 x (mem_univ _) y (mem_univ _) h.ne missing
    apply CliqueMinorFree.anti hL
    intro a b e
    rcases e with old|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact sub old
    · exact h
    · exact h.symm
  rwa [le_antisymm sub le]

theorem completion (hf : ¬ HasK5 G) :
    ∃ L : SimpleGraph V, G ≤ L ∧ IsMaxK5Free L univ ∧ K5Decomp L univ := by
  obtain ⟨L,l,h⟩ := exists_isMaxK5Free (S := univ)
    (fun u _ _ => mem_univ u) ((agrees G).mpr hf)
  exact ⟨L,l,h,maximalDecomp h⟩

/-- A nontrivial top-level clique sum with its two subdecompositions. -/
def SplitAt (L : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B : Finset V, S = A ∪ B ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A ∧ 2 ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ 3 ∧
    (∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → L.Adj u v) ∧
    (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ L.Adj u v) ∧
    K5Decomp L A ∧ K5Decomp L B

theorem split [DecidableRel G.Adj] (m : Minimal G) (sub : G ≤ H)
    {S : Finset V} (hd : K5Decomp H S) (full : S = univ) : SplitAt H S := by
  cases hd with
  | planar hp =>
    rw [full] at hp
    exact (planarExclusion m (H := LeanPool.K5MinorFreeChoosability.restrict H (↑(univ : Finset V)))
      (fun {a b} h => ⟨sub h,mem_univ _,mem_univ _⟩) hp).elim
  | wagner hw =>
    rw [full] at hw
    exact (wagnerExclusion m sub hw).elim
  | @glue A B h1 h2 hk hc hn da db =>
    have s : Separation G A B :=
      ⟨full.symm,h1,h2,fun a ha h b hb k e => hn a ha h b hb k (sub e)⟩
    exact ⟨A,B,rfl,h1,h2,s.order m,hk,hc,hn,da,db⟩

/-- Open proof obligation. No proof of this proposition is assumed as an axiom. -/
def Remaining : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (F L : SimpleGraph U)
    [DecidableRel F.Adj] [DecidableRel L.Adj],
    Minimal F → F ≤ L → IsMaxK5Free L univ → SplitAt L univ → RimDecomp L univ →
    ∃ C : Frame F L, ∀ b ∈ C.groups, Exceptions F L b

theorem conditional604 (step : Remaining) : Target := by
  classical
  apply reduceToMinimal
  intro U _ F _ m
  obtain ⟨L,h,hm,hd⟩ := completion m.eligible.2.2.2
  obtain ⟨C,ex⟩ := step F L m h hm (split m h hd rfl) (withRims hd (Tight.root hm))
  exact C.contradiction m h hm.2.1 ex

#print axioms split
#print axioms completion
#print axioms conditional604
#check conditional604
end Dai604
