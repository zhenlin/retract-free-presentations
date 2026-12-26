/-
Released under the CC0 1.0 public domain dedication, as described in the file LICENSE.
-/
module

public import RetractFree

/-!
# Retract-free presentations of presentable objects: proofs

The statements of `Challenge.lean`, deduced from the main theorem of `RetractFree.lean`.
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
  obtain ⟨J, _, hJ, ⟨p⟩⟩ :=
    (IsCardinalLocallyPresentable.isCardinalPresentable_iff_exists_colimitsOfShape h X).1 ‹_›
  exact ⟨J, inferInstance, p.diag, hJ, p.prop_diag_obj,
    ⟨p.isColimit.coconePointUniqueUpToIso (colimit.isColimit p.diag)⟩⟩

/-- Let `κ ≤ κ'` be regular cardinals and let `C` be a locally `κ`-presentable category. Then an
object in `C` is `κ'`-presentable if and only if it is a colimit of a `κ'`-small diagram of
`κ`-presentable objects.

Here `P.colimitsOfShape J X` is Mathlib's predicate for `X` being the vertex of a colimit cocone on
a diagram of shape `J` whose objects satisfy `P`. The implication from right to left is standard. -/
theorem isCardinalPresentable_iff (h : κ ≤ κ') (X : C) :
    IsCardinalPresentable X κ' ↔ ∃ (J : Type w) (_ : SmallCategory J),
      HasCardinalLT (Arrow J) κ' ∧ (isCardinalPresentable C κ).colimitsOfShape J X :=
  IsCardinalLocallyPresentable.isCardinalPresentable_iff_exists_colimitsOfShape h X

end RetractFree
