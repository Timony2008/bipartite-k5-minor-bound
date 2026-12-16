module

public import Std

@[expose] public section

/-! Numerical reductions in Tianyue Dai's manuscript.
All sizes are natural numbers. No dimension formula for a cycle space is used. -/
namespace Dai604

/-- The comparison with a proper minor of order at least three.
Here d vertices and b edges disappear. -/
theorem comparison {n m d b n' m' : Nat}
    (nv : n = n' + d) (ne : m = m' + b)
    (bad : 5*n ≤ 2*m + 9) (smaller : 2*m' + 9 ≤ 5*n') :
    5*d ≤ 2*b ∧ (2*b = 5*d → 2*m' + 9 = 5*n') := by omega

theorem minDegree {n m n' m' degree : Nat}
    (nv : n = n' + 1) (ne : m = m' + degree)
    (bad : 5*n ≤ 2*m + 9) (smaller : 2*m' + 9 ≤ 5*n') :
    3 ≤ degree := by
  have := (comparison nv ne bad smaller).1
  omega

/-- Order and edge growth when adjoining triangles with nonempty intersection. -/
inductive Growth : Nat → Nat → Prop
| start : Growth 3 3
| one {h e} : Growth h e → Growth (h+1) (e+2)
| two {h e} : Growth h e → Growth (h+2) (e+3)
| extra {h e} : Growth h e → Growth h (e+1)

theorem Growth.bound {h e} (g : Growth h e) :
    3 ≤ h ∧ 3 ≤ e ∧ 3*h ≤ 2*e+3 := by
  induction g <;> omega

/-- h vertices in A, e monochromatic edges, w attached centres, x exterior vertices.
The fields describe the independent graph-theoretic inputs after minimality. -/
structure LocalData (h e w x m : Nat) : Prop where
  growth : Growth h e
  capacity : 3*w ≤ 6*h
  bad : 5*(h+w+x) ≤ 2*m+9
  outsideSmall : x ≤ 2 → m ≤ 6*h + (if x = 2 then 1 else 0)
  delete : 3 ≤ x → 5*(h+w) ≤ 12*h
  diamond : h = 4 → e = 5 → x = 0 → m ≤ 3*w+1
  bowtie : h = 5 → e = 6 → x = 0 → m ≤ 3*w
  triangleSmall : h = 3 → x ≤ 2 →
    (m ≤ 18 ∧ m ≤ 3*(w+x) ∧ (w+x = 6 → m ≠ 18)) ∨ (x = 2 ∧ m ≤ 3*w+4)
  triangleLarge : h = 3 → w = 4 → x ≤ 2

theorem localBound {h e w x m : Nat} (D : LocalData h e w x m) :
    h+w ≤ 2*e := by
  have hg := D.growth.bound
  have cap := D.capacity
  have bad := D.bad
  by_cases hx : 3 ≤ x
  · have hd := D.delete hx
    have t := D.triangleLarge
    omega
  · have small := D.outsideSmall (by omega)
    by_cases ht : h = 3
    · have := D.triangleSmall ht (by omega)
      omega
    · have d := D.diamond
      have b := D.bowtie
      by_cases hi : 7 ≤ h
      · apply Nat.le_of_not_gt
        intro fail
        have : 2*h ≤ w+2 := by omega
        split at small <;> omega
      have : h = 4 ∨ h = 5 ∨ h = 6 := by omega
      rcases this with rfl|rfl|rfl <;> split at small <;> omega

#print axioms localBound
end Dai604
