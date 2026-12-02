import PshashFormal.Spread

namespace PshashFormal.Basic

structure Source (l : Nat) (α : Type) where
  lst : Fin l -> α
  uniq : ∀ i : Fin l, ∀ i' : Fin l, (lst i = lst i') -> i = i'

infixl:70 " @ " => Source.lst

structure Config (l : Nat) (α : Type) where
  lens : Fin l -> Nat
  elts : (src_idx : Fin l) -> (idx : Fin (lens src_idx)) -> α
  uniq :
    ∀ i : Fin l, ∀ i' : Fin l,
    ∀ j : Fin (lens i), ∀ j' : Fin (lens i'),
    elts i j = elts i' j' -> ∃ h : i = i', (h ▸ j) = j'

def Config.srcAt {l : Nat} {α : Type} (self : Config l α) (i : Fin l) : Source (self.lens i) α
:= {
  lst j := self.elts i j,
  uniq k k' := by
    intro lst_eq
    rcases (self.uniq i i k k' lst_eq) with ⟨_, keq⟩
    simpa using keq
}

def fact : Nat -> Nat
| 0 => 1
| n + 1 => (n + 1) * fact n

notation:10000 n "!" => fact n

#eval let k := 5; (k)!

def rel_fact : Nat -> Nat -> Nat
| _, 0 => 1
| n, m + 1 => n * rel_fact (n - 1) m

notation:71 "(" n " | " m ")!" => rel_fact n m

theorem rel_fac_prop :
  ∀ n : Nat, rel_fact n n = fact n ∧ rel_fact n 1 = n
:= by
  intro n
  induction n with
  | zero => simp [fact, rel_fact]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    constructor
    change (k+1) * (k | k)! = (k+1) * fact k
    rw [ih1]
    change (k+1) * 1 = k+1
    simp

end Basic
