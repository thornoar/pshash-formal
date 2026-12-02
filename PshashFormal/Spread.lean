namespace PshashFormal.Spread

open Function
open Nat

-- inductive NatExt
-- | fin (n : Nat)
-- | infty
--
-- abbrev init : NatExt -> Type
-- | NatExt.fin n => Fin n
-- | NatExt.infty => Nat
--
-- notation:100 "∞" => NatExt.infty
--
-- instance : Coe Nat NatExt where
--   coe := NatExt.fin

abbrev FiniteProp (α : Type)
:= ∃ n : Nat, ∃ f : α -> Fin n, Injective f

class Finite (α : Type) where
  finite : FiniteProp α

abbrev dist (a b : Nat) : Nat := max (a - b) (b - a)

abbrev spr_ge {α : Type} [Finite α] (f : Nat -> α) (n : Nat) : Prop
:= ∀ k1 k2 : Nat, k1 ≠ k2 -> f k1 = f k2 -> dist k1 k2 ≥ n

abbrev spr_eq {α : Type} [Finite α] (f : Nat -> α) (n : Nat) : Prop
:= spr_ge f n ∧ ∀ n' : Nat, n' > n -> ¬ spr_ge f n'

abbrev injective_on {α : Type} (n : Nat) (f : Nat -> α)
:= ∀ i j : Fin n, f ↑i = f ↑j -> i = j

abbrev surjective_on {α : Type} (n : Nat) (f : Nat -> α)
:= ∀ a : α, ∃ i : Fin n, f ↑i = a

abbrev bijective_on {α : Type} (n : Nat) (f : Nat -> α)
:= injective_on n f ∧ surjective_on n f

abbrev periodic {α : Type} (f : Nat -> α) (n : Nat)
:= ∀ k : Nat, f (k + n) = f k

theorem fin_dist {n : Nat} :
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

theorem spr_impl_inj {A : Type} [Finite A] (f : Nat -> A) (n : Nat) :
  spr_ge f n -> injective_on n f
:= by
  intro sprh
  intro k1 k2 eqh
  apply Classical.byContradiction
  intro h
  have hNat : (k1 : Nat) ≠ (k2 : Nat) := Fin.val_ne_of_ne h
  have big_dist : dist k1 k2 ≥ n := sprh k1 k2 hNat eqh
  have small_dist : dist k1 k2 < n := fin_dist k1 k2 h
  omega

theorem spr_bij_period {A : Type} [Finite A] (f : Nat -> A) (n : Nat) :
  spr_ge f n -> bijective_on n f -> periodic f n
:= by
  intro sprh bih
  rcases bih with ⟨injh, surjh⟩
  intro k
  

end Spread
