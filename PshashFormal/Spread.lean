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

abbrev spr_prop {α : Type} [Finite α] (f : Nat -> α) (n : Nat) : Prop
:= ∀ k1 k2 : Nat, k1 ≠ k2 -> f k1 = f k2 -> dist k1 k2 ≥ n

abbrev spr {α : Type} [Finite α] (f : Nat -> α) (n : Nat) : Prop
:= spr_prop f n ∧ ∀ n' : Nat, n' > n -> ¬ spr_prop f n'

abbrev injective_on {α : Type} (n : Nat) (f : Nat -> α)
:= ∀ i j : Fin n, f ↑i = f ↑j -> i = j

theorem apart_eq {n : Nat} :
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

theorem spr_impl_inj {α : Type} [Finite α] (f : Nat -> α) (n : Nat) :
  spr f n -> injective_on n f
:= by
  intro sprh
  rcases sprh with ⟨sprproph, _⟩
  intro k1 k2 eqh
  sorry

end Spread
