namespace PshashFormal.SetTheory

notation "byContra" => Classical.byContradiction

open Function
open Nat

class Finite (A : Type) where
  finite : ∃ n : Nat, ∃ f : A -> Fin n, Injective f

theorem forall_push_not {α : Type} {P : α -> Prop} :
  (¬ ∀ x : α, ¬ P x) ->
  ∃ x : α, P x
:= by
  intro nfh
  apply byContra
  intro neh
  apply nfh
  intro x xh
  exact neh ⟨x, xh⟩

theorem comp_inj {α β γ : Type} {f : α -> β} {g : β -> γ} :
  Injective f -> Injective g -> Injective (g ∘ f)
:= by
  intro finj ginj
  intro _ _ eqh
  exact finj (ginj eqh)

theorem fin_no_inj {A : Type} {n m : Nat} :
  (∃ f : A -> Fin n, Injective f) -> 
  m > n ->
  ∀ g : Fin m -> A, ¬ Injective g
:= by
  intro fh gth
  rcases fh with ⟨f, finj⟩
  apply byContra
  intro op
  replace op : ∃ g : Fin m -> A, Injective g := forall_push_not op
  rcases op with ⟨g, ginj⟩
  let h : Fin m -> Fin n := f ∘ g
  have hinj : Injective h := comp_inj ginj finj


  sorry
  -- change ∃ g : Fin m -> A, Injective g at op

end SetTheory
