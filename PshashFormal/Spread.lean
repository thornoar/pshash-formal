namespace PshashFormal.Spread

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

abbrev spr {α : Type} {αfin : Finite} (f : Nat -> α) (n : Nat) : Prop
:= ∀

end Spread
