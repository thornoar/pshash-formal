import PshashFormal.SetTheory

namespace PshashFormal.Spread

open Function
open Nat
open SetTheory

abbrev dist (a b : Nat) : Nat := max (a - b) (b - a)

abbrev spr_ge {A : Type} (f : Nat -> A) (n : Nat) : Prop
:= ∀ k1 k2 : Nat, k1 ≠ k2 -> f k1 = f k2 -> dist k1 k2 ≥ n

abbrev spr_le {A : Type} (f : Nat -> A) (n : Nat) : Prop
:= ∀ n' : Nat, n' > n -> ¬ spr_ge f n'

abbrev spr_eq {A : Type} (f : Nat -> A) (n : Nat) : Prop
:= spr_ge f n ∧ spr_le f n

abbrev injective_on {A : Type} (n : Nat) (f : Nat -> A)
:= ∀ i j : Fin n, f ↑i = f ↑j -> i = j

abbrev surjective_on {A : Type} (n : Nat) (f : Nat -> A)
:= ∀ a : A, ∃ i : Fin n, f ↑i = a

abbrev bijective_on {A : Type} (n : Nat) (f : Nat -> A)
:= injective_on n f ∧ surjective_on n f

abbrev periodic {A : Type} (f : Nat -> A) (n : Nat)
:= ∀ k : Nat, f (k + n) = f k

theorem finite_cod_has_spr {A : Type} [inst : Finite A] (f : Nat -> A) :
  (∃ n : Nat, spr_eq f n) ∧ (∀ n1 n2 : Nat, spr_eq f n1 ∧ spr_eq f n2 -> n1 = n2)
:= by
  rcases inst with ⟨m, g, injh⟩
  constructor
  have le_m : spr_le f m := by
    sorry
  sorry
  sorry

theorem fin_dist_bound {n : Nat} :
  ∀ k1 k2 : Fin n, k1 ≠ k2 -> dist k1 k2 < n
:= by
  intro k1 k2 neh
  change Nat.max (↑k1 - ↑k2) (↑k2 - ↑k1) < n
  rw [Nat.max_lt]
  constructor
  calc
    ↑k1 - ↑k2 ≤ ↑k1 := Nat.sub_le ↑k1 ↑k2
    _ < n := Fin.isLt k1
  calc
    ↑k2 - ↑k1 ≤ ↑k2 := Nat.sub_le ↑k2 ↑k1
    _ < n := Fin.isLt k2  

theorem spr_impl_inj {A : Type} (f : Nat -> A) (n : Nat) :
  spr_ge f n -> injective_on n f
:= by
  intro sprh
  intro k1 k2 eqh
  apply Classical.byContradiction
  intro h
  have hNat : (k1 : Nat) ≠ (k2 : Nat) := Fin.val_ne_of_ne h
  have big_dist : dist k1 k2 ≥ n := sprh k1 k2 hNat eqh
  have small_dist : dist k1 k2 < n := fin_dist_bound k1 k2 h
  omega

-- theorem spr_bij_period {A : Type} (f : Nat -> A) (n : Nat) :
--   spr_ge f n -> bijective_on n f -> periodic f n
-- := by
--   intro sprh bih
--   rcases bih with ⟨_, surjh⟩
--   intro k
  

end Spread
