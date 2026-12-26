/-
Released under the CC0 1.0 public domain dedication, as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Retract-free presentations of presentable objects: statements

Let `κ ≤ κ'` be regular cardinals. In a locally `κ`-presentable category, it is easy to see that
every `κ'`-presentable object is a *retract* of the colimit of a `κ'`-small diagram of
`κ`-presentable objects. The theorems below say that it *is* such a colimit.

This is stated in J. Adámek and J. Rosický, *Locally presentable and accessible categories* (1994),
Remark 1.30, with a proof by reference to M. Makkai and R. Paré, *Accessible categories* (1989),
pp. 35–37. How the cited argument gives the result has been questioned; see
https://mathoverflow.net/q/325278, where R. Barton gives a proof by other means.

All notions are Mathlib's. In particular:

* `IsCardinalLocallyPresentable C κ` says that `C` is locally `κ`-presentable;
* `IsCardinalPresentable X κ` says that `X` is `κ`-presentable, i.e. that the functor represented
  covariantly by `X` preserves `κ`-filtered colimits;
* `HasCardinalLT (Arrow J) κ'` says that `J` has fewer than `κ'` morphisms, hence also fewer than
  `κ'` objects.

This file only contains statements. The proofs are in `RetractFree.lean` and `Solution.lean`.
-/

public section

universe w v u

open CategoryTheory Limits

namespace RetractFree

variable {C : Type u} [Category.{v} C] {κ κ' : Cardinal.{w}} [Fact κ.IsRegular] [Fact κ'.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-- Let `κ ≤ κ'` be regular cardinals and let `C` be a locally `κ`-presentable category. Then every
`κ'`-presentable object `X` in `C` is isomorphic to the colimit of a diagram `F : J ⥤ C`, where `J`
is a small category with fewer than `κ'` morphisms and every `F.obj j` is `κ`-presentable.

`X` is not merely a retract of the colimit. The category `J` is not claimed to be `κ`-filtered. -/
theorem exists_iso_colimit (h : κ ≤ κ') (X : C) [IsCardinalPresentable X κ'] :
    ∃ (J : Type w) (_ : SmallCategory J) (F : J ⥤ C),
      HasCardinalLT (Arrow J) κ' ∧ (∀ j, IsCardinalPresentable (F.obj j) κ) ∧
        Nonempty (X ≅ colimit F) := by
  sorry

/-- Let `κ ≤ κ'` be regular cardinals and let `C` be a locally `κ`-presentable category. Then an
object in `C` is `κ'`-presentable if and only if it is a colimit of a `κ'`-small diagram of
`κ`-presentable objects.

Here `P.colimitsOfShape J X` is Mathlib's predicate for `X` being the vertex of a colimit cocone on
a diagram of shape `J` whose objects satisfy `P`. The implication from right to left is standard. -/
theorem isCardinalPresentable_iff (h : κ ≤ κ') (X : C) :
    IsCardinalPresentable X κ' ↔ ∃ (J : Type w) (_ : SmallCategory J),
      HasCardinalLT (Arrow J) κ' ∧ (isCardinalPresentable C κ).colimitsOfShape J X := by
  sorry

end RetractFree
