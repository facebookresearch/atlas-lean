/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.PositiveRelevant

/-!
# Correspondence for TWJ⁺

The three extra axiom schemes of TWJ⁺ characterize its frames, individually as well as jointly.
For necessity we choose valuations built from the upward closure of a single point and its
successive images under the ternary relation. This is a frame correspondence, not a canonical
model construction for completeness. The two-point right-projection frame shows why the
constant-free E⁺ schemes do not force a right normal witness. For the positive schemes and
the comparison with the language containing the normality constant, see Knudstorp,
*Undecidability in relevant logic*, §2.1, footnote 2, and
[§2, Proposition 2.7](https://arxiv.org/abs/2605.29880v2).
-/

@[expose] public section

namespace MathlibExt.Logic.PositiveRelevant.Frame

variable {K : Type*} (F : Frame K)

private structure Region where
  carrier : Set K
  up : ∀ {x y}, x ∈ carrier → F.below x y → y ∈ carrier

private def cone (x : K) : Region F where
  carrier := {y | F.below x y}
  up hx hxy := F.trans hx hxy

private def image (x : K) (U : Region F) : Region F where
  carrier := {z | ∃ y ∈ U.carrier, F.rel x y z}
  up := by
    rintro z w ⟨y, hy, hr⟩ hzw
    exact ⟨y, hy, F.weaken hr (F.refl _) (F.refl _) hzw⟩

/-- Three independently chosen upsets suffice to test each of these schemes. -/
private def three (A B C : Region F) : F.Valuation where
  atAtom := fun | 0 => A.carrier | 1 => B.carrier | _ => C.carrier
  up i := by
    rcases i with _ | (_ | i) <;> first | exact A.up | exact B.up | exact C.up

private abbrev p := Formula.atom 0
private abbrev q := Formula.atom 1
private abbrev r := Formula.atom 2

private theorem from_image_cone {x y z : K} (hz : z ∈ (image F x (cone F y)).carrier) :
    F.rel x y z := by
  obtain ⟨u, hu, h⟩ := hz
  exact F.weaken h (F.refl _) hu (F.refl _)

/-- On a Routley–Meyer frame, every instance of `((a → b) ∧ (b → c)) → (a → c)` is valid iff
`x · y ⊆ x · (x · y)` for all points `x, y`. -/
theorem syll_iff : F.ValidScheme .syll ↔ F.Syll := by
  constructor
  · intro h x y z hr
    let A := cone F y
    let B := image F x A
    let V := three F A B (image F x B)
    have hpq : F.Sat V (.imp p q) x := fun u v huv hu => ⟨u, hu, huv⟩
    have hqr : F.Sat V (.imp q r) x := fun u v huv hu => ⟨u, hu, huv⟩
    have hpr := (F.valid_imp_iff _ _).1 (h p q r) V x ⟨hpq, hqr⟩
    obtain ⟨v, hv, hvz⟩ := hpr hr (F.refl y)
    exact ⟨v, from_image_cone F hv, hvz⟩
  · exact F.validScheme_of_condition .syll

/-- Every instance of prefixing, `(a → b) → ((c → a) → (c → b))`, is valid on a frame iff
`(x · y) · z ⊆ x · (y · z)` for all points. The product inclusion is only in this direction. -/
theorem prefix_iff : F.ValidScheme .prefixing ↔ F.Prefix := by
  constructor
  · intro h x y u z w hu hw
    let C := cone F z
    let A := image F y C
    let V := three F A (image F x A) C
    have hpq : F.Sat V (.imp p q) x := fun i j hij hi => ⟨i, hi, hij⟩
    have hrp : F.Sat V (.imp r p) y := fun i j hij hi => ⟨i, hi, hij⟩
    have e := (F.valid_imp_iff _ _).1 (h p q r) V x hpq
    obtain ⟨v, hv, hvw⟩ := e hu hrp hw (F.refl z)
    exact ⟨v, from_image_cone F hv, hvw⟩
  · exact F.validScheme_of_condition .prefixing

/-- Every instance of suffixing, `(a → b) → ((b → c) → (a → c))`, is valid on a frame iff
`(x · y) · z ⊆ y · (x · z)` for all points. -/
theorem suffix_iff : F.ValidScheme .suffix ↔ F.Suffix := by
  constructor
  · intro h x y u z w hu hw
    let A := cone F z
    let B := image F x A
    let V := three F A B (image F y B)
    have hpq : F.Sat V (.imp p q) x := fun i j hij hi => ⟨i, hi, hij⟩
    have hqr : F.Sat V (.imp q r) y := fun i j hij hi => ⟨i, hi, hij⟩
    have e := (F.valid_imp_iff _ _).1 (h p q r) V x hpq
    obtain ⟨v, hv, hvw⟩ := e hu hqr hw (F.refl z)
    exact ⟨v, from_image_cone F hv, hvw⟩
  · exact F.validScheme_of_condition .suffix

private theorem pseudo_of_valid (h : F.ValidScheme .pseudoMP) (x : K) : F.rel x x x := by
  let A := cone F x
  let V := three F A (image F x A) A
  have hpq : F.Sat V (.imp p q) x := fun i j hij hi => ⟨i, hi, hij⟩
  exact from_image_cone F ((F.valid_imp_iff _ _).1 (h p q r) V x ⟨F.refl x, hpq⟩)

private theorem contract_of_valid (h : F.ValidScheme .contract) {x y z : K} (hr : F.rel x y z) :
    ∃ u, F.rel x y u ∧ F.rel u y z := by
  let A := cone F y
  let B : Region F := {
    carrier := {w | ∃ v, F.rel x y v ∧ F.rel v y w}
    up := by
      rintro u w ⟨v, hv, hvu⟩ huw
      exact ⟨v, hv, F.weaken hvu (F.refl _) (F.refl _) huw⟩ }
  let V := three F A B A
  have hx : F.Sat V (.imp p (.imp p q)) x := by
    intro i v hiv hi j w hjw hj
    exact ⟨v, F.weaken hiv (F.refl _) hi (F.refl _), F.weaken hjw (F.refl _) hj (F.refl _)⟩
  exact (F.valid_imp_iff _ _).1 (h p q r) V x hx hr (F.refl y)

private theorem exchange_of_valid (h : F.ValidScheme .assertion) {x y z : K} (hr : F.rel x y z) :
    F.rel y x z := by
  let A := cone F x
  let V := three F A (image F y A) A
  have hpq : F.Sat V (.imp p q) y := fun i j hij hi => ⟨i, hi, hij⟩
  exact from_image_cone F ((F.valid_imp_iff _ _).1 (h p q r) V x (F.refl x) hr hpq)

/-- Every instance of pseudo-modus ponens, `(a ∧ (a → b)) → b`, is valid on a frame iff
`x ∈ x · x` for every point `x`. -/
theorem pseudoMP_iff : F.ValidScheme .pseudoMP ↔ ∀ x, F.rel x x x :=
  ⟨pseudo_of_valid F, F.validScheme_of_condition .pseudoMP⟩

/-- Every instance of contraction, `(a → (a → b)) → (a → b)`, is valid on a frame iff
`x · y ⊆ (x · y) · y` for all points `x, y`. -/
theorem contract_iff : F.ValidScheme .contract ↔ F.Condition .contract :=
  ⟨fun h _ _ _ hr => contract_of_valid F h hr, F.validScheme_of_condition .contract⟩

/-- Every instance of assertion, `a → ((a → b) → b)`, is valid on a frame iff
`x · y ⊆ y · x` for all points (equivalently, the product is commutative). -/
theorem assertion_iff : F.ValidScheme .assertion ↔ F.Condition .assertion :=
  ⟨fun h _ _ _ hr => exchange_of_valid F h hr, F.validScheme_of_condition .assertion⟩

/-- On frames validating the assertion scheme, each point has a normal right witness:
apply exchange to the normal left witness for reflexivity. -/
private theorem rightNormal_of_assertion (h : F.ValidScheme .assertion) (x : K) :
    ∃ n ∈ F.normal, F.rel x n x := by
  obtain ⟨n, hn, hr⟩ := F.refl x
  exact ⟨n, hn, exchange_of_valid F h hr⟩

/-- For `L` equal to TWJ⁺, C⁺, T⁺ or R⁺, a Routley–Meyer frame satisfies all the structural
laws of `Frame.ForSystem L` **if and only if** every `L`-derivable formula is valid on the
frame. The forward direction is soundness; in the reverse direction R⁺ assertion forces
exchange and hence right normal witnesses. The equivalence does not include E⁺. -/
theorem forSystem_iff_of_ne_e {L : System} (hne : L ≠ .e) :
    F.ForSystem L ↔ ∀ a, Derives L a → F.Valid a := by
  constructor
  · exact fun h _ => F.sound h
  · intro h
    have ax (s : Scheme) (hs : L.includes s) : F.ValidScheme s :=
      fun a b c => h _ (.ax s hs a b c)
    refine ⟨F.syll_iff.1 (ax _ trivial), F.prefix_iff.1 (ax _ trivial),
      F.suffix_iff.1 (ax _ trivial), fun hs => pseudo_of_valid F (ax _ hs),
      fun hs _ _ _ hr => contract_of_valid F (ax _ hs) hr, ?_,
      fun hs _ _ _ hr => exchange_of_valid F (ax _ hs) hr⟩
    intro hs
    have hR := (show L = .e ∨ L = .r from hs).resolve_left hne
    exact rightNormal_of_assertion F (ax .assertion hR)

/-- Every TWJ⁺ theorem is valid on a frame iff all three structural inclusions hold there
for all points: `x · y ⊆ x · (x · y)`, `(x · y) · z ⊆ x · (y · z)`, and
`(x · y) · z ⊆ y · (x · z)`. -/
theorem twj_frame_iff : F.ForSystem .twj ↔ ∀ a, Derives .twj a → F.Valid a :=
  F.forSystem_iff_of_ne_e (by decide)

/-- The first extension is strict (§2.2, footnote 3). On two points let the sole normal point
act by the identity on the left and the other point by the empty relation. This validates TWJ⁺
but refutes pseudo-modus ponens. -/
theorem twj_ssubset_c : System.twj.logic ⊂ System.c.logic := by
  let D : FrameData Bool := ⟨fun x y z => x = false ∧ y = z, {false}⟩
  have eqv {x y : Bool} : D.below x y ↔ x = y := by
    change (∃ n : Bool, n ∈ ({false} : Set Bool) ∧ n = false ∧ x = y) ↔ _
    simp
  let G : Frame Bool := {
    toFrameData := D
    refl := fun _ => eqv.2 rfl
    trans := fun h k => eqv.2 ((eqv.1 h).trans (eqv.1 k))
    normal_up := fun hn h => eqv.1 h ▸ hn
    weaken := by
      intro x y z x' y' z' hr hx hy hz
      obtain rfl := eqv.1 hx
      obtain rfl := eqv.1 hy
      obtain rfl := eqv.1 hz
      exact hr }
  have twj : G.ForSystem .twj := by
    constructor
    · rintro x y z ⟨rfl, rfl⟩
      exact ⟨y, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro x y u z w ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact ⟨z, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro x y u z w ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact ⟨z, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    all_goals simp [System.includes]
  refine ⟨system_inclusions.1, fun h => ?_⟩
  have valid : G.ValidScheme .pseudoMP := fun a b c => G.sound twj
    (h (show Derives .c _ from .ax .pseudoMP (by simp [System.includes]) a b c))
  exact Bool.noConfusion (pseudo_of_valid G valid true).1

-- On the two-point right-projection frame every product x · y is {y}. Only false is normal.
private def projectionData : FrameData Bool := ⟨fun _ y z => y = z, {false}⟩

private theorem projection_below {x y : Bool} : projectionData.below x y ↔ x = y := by
  change (∃ n : Bool, n ∈ ({false} : Set Bool) ∧ x = y) ↔ _
  simp

private def projectionFrame : Frame Bool where
  toFrameData := projectionData
  refl _ := projection_below.2 rfl
  trans h k := projection_below.2 ((projection_below.1 h).trans (projection_below.1 k))
  normal_up hn h := projection_below.1 h ▸ hn
  weaken hr _ hy hz := (projection_below.1 hy).trans (hr.trans (projection_below.1 hz))

private theorem projection_t : projectionFrame.ForSystem .t := by
  constructor
  · exact fun _ y _ hr => ⟨y, rfl, hr⟩
  · exact fun _ _ _ z _ _ hw => ⟨z, rfl, hw⟩
  · exact fun _ _ _ z _ _ hw => ⟨z, rfl, hw⟩
  · exact fun _ _ => rfl
  · exact fun _ _ y _ hr => ⟨y, rfl, hr⟩
  · simp [System.includes]
  · simp [System.includes]

-- Implication means global entailment at every point, so □a means truth everywhere.
private theorem projection_imp (V : projectionFrame.Valuation) (a b : Formula) (x : Bool) :
    projectionFrame.Sat V (.imp a b) x ↔ ∀ y, projectionFrame.Sat V a y →
      projectionFrame.Sat V b y := by
  constructor
  · exact fun h y hy => h (y := y) rfl hy
  · rintro h y z (rfl : y = z) hy
    exact h y hy

private theorem projection_box (V : projectionFrame.Valuation) (a : Formula) (x : Bool) :
    projectionFrame.Sat V a.box x ↔ ∀ y, projectionFrame.Sat V a y := by
  rw [Formula.box, projection_imp]
  exact ⟨fun h y => h y ((projection_imp V a a y).2 (fun _ ha => ha)), fun h y _ => h y⟩

private theorem projection_e {a : Formula} (d : Derives .e a) : projectionFrame.Valid a := by
  apply projectionFrame.valid_of_derives (L := .e) ?_ d
  intro s hs
  by_cases ht : System.t.includes s
  · exact projectionFrame.validScheme_of_forSystem projection_t s ht
  have extra : s = .elimE ∨ s = .meetE := by
    cases s <;> simp_all [System.includes]
  rcases extra with rfl | rfl
  · intro a b c
    apply (projectionFrame.valid_imp_iff _ _).2
    intro V x hx
    exact (projection_imp V _ b x).1 hx x ((projection_imp V a a x).2 (fun _ ha => ha))
  · intro a b c
    apply (projectionFrame.valid_imp_iff _ _).2
    intro V x hx
    exact (projection_box V (.conj a b) x).2 fun y =>
      ⟨(projection_box V a x).1 hx.1 y, (projection_box V b x).1 hx.2 y⟩

/-- There exists a Routley–Meyer frame on two points that validates every derivation of
constant-free positive E⁺ but at `true` has no normal `n` with `R true n true`. Take
`x · y = {y}` and `N = {false}`: then implication tests global entailment, so `□a` tests truth
of `a` everywhere. Both positive E schemes hold, whereas `true ∉ true · N`. -/
public theorem positiveE_without_rightNormal : ∃ F : Frame Bool,
    (∀ a, Derives .e a → F.Valid a) ∧ ¬ ∃ n ∈ F.normal, F.rel true n true := by
  refine ⟨projectionFrame, fun _ => projection_e, ?_⟩
  rintro ⟨n, hn, hr⟩
  exact Bool.noConfusion ((show n = false from hn).symm.trans (show n = true from hr))

end MathlibExt.Logic.PositiveRelevant.Frame
