import Mathlib

open MvPolynomial

abbrev BilgiciQ1.R := MvPolynomial (Fin 9) (ZMod 19)

open BilgiciQ1

/-- The paper numbers its nine variables from 1 to 9. -/
def BilgiciQ1.index (i : Fin 9) : ℤ := (i.val : ℤ) + 1

def BilgiciQ1.sign (n : ℤ) : ZMod 19 := if n % 2 = 0 then 1 else -1

/-- The signed extension of the nine variables to integer indices in (6.1). -/
noncomputable def BilgiciQ1.Z (x : ℤ) : R :=
  if x % 19 = 0 then 0 else
    C (sign (x / 19)) * X (Fin.ofNat 9 (min (x % 19) (19 - x % 19) - 1).toNat)

def BilgiciQ1.weight (i : Fin 9) : ZMod 19 :=
  (((9 - index i) * (10 - index i) / 2 : ℤ) : ZMod 19)

noncomputable def BilgiciQ1.paperC : R :=
  ∑ a ∈ Finset.Icc (1 : ℤ) 9, C (sign a * 2 * (a : ZMod 19)) * Z a

noncomputable def BilgiciQ1.paperB : R :=
  ∑ p ∈ ((Finset.Icc (1 : ℤ) 9 ×ˢ Finset.Icc (1 : ℤ) 9)).filter (fun p => p.1 < p.2),
    C (-3 * sign (p.1 + p.2) * (p.1 : ZMod 19) * (p.2 : ZMod 19) *
      ((p.2 : ZMod 19) ^ 2 - (p.1 : ZMod 19) ^ 2)) *
      ((Z p.1 * Z p.2) * (Z (p.1 + p.2) * Z (p.2 - p.1)))

noncomputable def BilgiciQ1.F11 : R :=
  weightedHomogeneousComponent weight (11 : ZMod 19) (paperB * paperC ^ 3)

noncomputable def BilgiciQ1.S_Z : R :=
  Z 1 * Z 7 * Z 8 - Z 2 * Z 3 * Z 5 + Z 4 * Z 6 * Z 9

noncomputable def BilgiciQ1.theta : (ℤ × ℤ × ℤ × ℤ) → R
  | (a,b,c,d) => (Z (a+d) * Z (a-d)) * (Z (b+c) * Z (b-c))
      - (Z (a+c) * Z (a-c)) * (Z (b+d) * Z (b-d))
      + (Z (a+b) * Z (a-b)) * (Z (c+d) * Z (c-d))

noncomputable def BilgiciQ1.ITheta : Ideal R := Ideal.span (Set.range theta)

/-- Bilgici, Question 1, algebraic existence clause. -/
def wishpool_target_prop : Prop :=
  ∃ q : R, q ≠ 0 ∧ q.IsHomogeneous 4 ∧ F11 - S_Z * q ∈ ITheta
