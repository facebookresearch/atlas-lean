/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DiskBookPages
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Tactic

/-! # The cyclic presentation complex and its disk-book covering -/
public noncomputable section
open Set Function Topology Metric
namespace CyclicDiskBook
local notation "Disk" => (Metric.closedBall (0 : ℂ) 1)
local notation "rotate" =>
  @SMul.smul Circle Disk (inferInstance : SMul (Metric.sphere (0 : ℂ) 1) Disk)
local notation "Cyc" n:arg => Multiplicative (ZMod n)
private def root (n : ℕ) [NeZero n] : Cyc n →* Circle := ZMod.toCircle.toMonoidHom

private lemma root_inj (n : ℕ) [NeZero n] : Injective (root n) :=
  ZMod.injective_toCircle.comp Multiplicative.toAdd.injective

private lemma root_pow (n : ℕ) [NeZero n] (x : Cyc n) : root n x ^ n = 1 := by
  change ZMod.toCircle x.toAdd ^ n = 1; rw [← AddChar.map_nsmul_eq_pow]; simp

private lemma all_roots (n : ℕ) [NeZero n] (w : Circle) (h : w ^ n = 1) :
    ∃ g : Cyc n, root n g = w := by
  let u : rootsOfUnity n Circle := ⟨toUnits w, (mem_rootsOfUnity' ..).mpr h⟩
  obtain ⟨g, hg⟩ := (bijective_rootsOfUnityAddChar n).surjective u
  exact
    ⟨Multiplicative.ofAdd g,
      congrArg (fun t : rootsOfUnity n Circle ↦ (t.val : Circle)) hg⟩

private def shiftRaw (n a : ℕ) [NeZero n] (g : Cyc n) : C(ZMod n × Disk, Space n a) :=
  ⟨fun p ↦ page n a (g.toAdd + p.1) p.2,
    continuous_prod_of_discrete_left.mpr (fun i ↦ pageC n a (g.toAdd + i))⟩

private lemma shift_ok (n a : ℕ) [NeZero n] (g : Cyc n) :
    FactorsThrough (shiftRaw n a g) (pages n a) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ e
  rcases (page_eq n a ..).mp e with ⟨rfl, rfl⟩ | ⟨l, r, e⟩
  · rfl
  · apply (page_eq n a ..).mpr; right; refine ⟨l, r, ?_⟩
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.coe_mul,
      mul_assoc, mul_assoc, e]

/-- The continuous self-map of `Space n a` induced by adding the label $g$ to every page label:
it sends `page n a i z` to `page n a (g + i) z`. -/
def shiftPages (n a : ℕ) [NeZero n] (g : Cyc n) :=
  (quotient n a).lift (shiftRaw n a g) (shift_ok n a g)

private lemma shift_at (n a : ℕ) [NeZero n] (g : Cyc n) (i : ZMod n) (z : Disk) :
    shiftPages n a g (page n a i z) = page n a (g.toAdd + i) z :=
  DFunLike.congr_fun ((quotient n a).lift_comp (shiftRaw n a g) (shift_ok n a g)) (i, z)

scoped instance action (n a : ℕ) [NeZero n] : MulAction (Cyc n) (Space n a) where
  smul := fun g x ↦ shiftPages n a g x
  one_smul
    x := by
    obtain ⟨⟨i, z⟩, rfl⟩ := (quotient n a).surjective x
    change shiftPages n a 1 (page n a i z) = page n a i z; rw [shift_at]
    change page n a (0 + i) z = _; rw [zero_add]
  mul_smul g h
    x := by
    obtain ⟨⟨i, z⟩, rfl⟩ := (quotient n a).surjective x
    change
      shiftPages n a (g * h) (page n a i z) =
        shiftPages n a g (shiftPages n a h (page n a i z))
    rw [shift_at, shift_at, shift_at]; change page n a ((g.toAdd + h.toAdd) + i) z = _
    rw [add_assoc]

lemma act_page (n a : ℕ) [NeZero n] (g : Cyc n) (i : ZMod n) (z : Disk) :
    g • page n a i z = page n a (g.toAdd + i) z :=
  shift_at ..

scoped instance continuousAction (n a : ℕ) [NeZero n] :
    ContinuousConstSMul (Cyc n) (Space n a) :=
  ⟨fun g ↦ (shiftPages n a g).continuous⟩

scoped instance freeAction (n a : ℕ) [NeZero n] : IsCancelSMul (Cyc n) (Space n a) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr; intro g x h
  obtain ⟨⟨i, z⟩, rfl⟩ := (quotient n a).surjective x
  change g • page n a i z = page n a i z at h; rw [act_page, page_eq] at h
  rcases h with ⟨e, _⟩ | ⟨hz, _, e⟩
  · apply Multiplicative.toAdd.injective
    exact add_right_cancel (b := i) (show g.toAdd + i = 0 + i by rw [zero_add]; exact e)
  · have nz : z.val ≠ 0 := fun e ↦ by simp [e] at hz
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc] at e
    have k : ((ZMod.toCircle g.toAdd) : ℂ) = 1 :=
      (mul_eq_right₀ (mul_ne_zero (Circle.coe_ne_zero _) (pow_ne_zero _ nz))).mp e
    apply (root_inj n); rw [map_one]; exact Subtype.ext k

variable {n d s a b : ℕ} [NeZero n] [NeZero d]

private def reduce (e : n = d * s) : Cyc n →* Cyc d :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (show d ∣ n from ⟨s, e⟩) (ZMod d)).toAddMonoidHom

omit [NeZero n] [NeZero d] in
private lemma onto_reduce (e : n = d * s) : Surjective (reduce e) :=
  ZMod.castHom_surjective ⟨s, e⟩

private lemma root_reduce (e : n = d * s) (x : Cyc n) :
    root d (reduce e x) = root n x ^ s := by
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective x.toAdd
  have h : x = Multiplicative.ofAdd (j : ZMod n) :=
    Multiplicative.toAdd.injective hj.symm
  rw [h]
  change
    ZMod.toCircle ((ZMod.castHom (show d ∣ n from ⟨s, e⟩) (ZMod d)) (j : ZMod n)) =
      ZMod.toCircle (j : ZMod n) ^ s
  rw [map_intCast]
  change
    AddCircle.toCircle (ZMod.toAddCircle (j : ZMod d)) =
      (AddCircle.toCircle (ZMod.toAddCircle (j : ZMod n))) ^ s
  rw [← AddCircle.toCircle_nsmul, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast, ←
    AddCircle.coe_nsmul]
  apply congrArg AddCircle.toCircle; apply congrArg (fun r : ℝ ↦ (r : UnitAddCircle))
  change (j : ℝ) / d = s • ((j : ℝ) / n); rw [nsmul_eq_mul]
  have hs : s ≠ 0 := fun eq ↦ NeZero.ne n (by simpa only [eq, mul_zero] using e)
  rw [e, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne d), Nat.cast_ne_zero.mpr hs]

-- In label coordinates the disk point stays fixed and the page index reduces modulo d.
-- On the boundary this is precisely raising the invariant circle coordinate to a power.
private def redRaw (e : n = d * s) (b : ℕ) : C(ZMod n × Disk, Space d b) :=
  ⟨fun p ↦ page d b (reduce e (Multiplicative.ofAdd p.1)).toAdd p.2,
    continuous_prod_of_discrete_left.mpr
      (fun i ↦ pageC d b (reduce e (Multiplicative.ofAdd i)).toAdd)⟩

private lemma red_ok (e : n = d * s) (h : b = a * s) :
    FactorsThrough (redRaw e b) (pages n a) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ eq
  rcases (page_eq n a ..).mp eq with ⟨rfl, rfl⟩ | ⟨hz, hw, eq⟩
  · rfl
  · apply (page_eq d b ..).mpr; right; refine ⟨hz, hw, ?_⟩
    change
      (root d (reduce e (Multiplicative.ofAdd i)) : ℂ) * z.val ^ b =
        (root d (reduce e (Multiplicative.ofAdd j)) : ℂ) * w.val ^ b
    rw [root_reduce, root_reduce, h, pow_mul, pow_mul, Circle.coe_pow, Circle.coe_pow, ←
      mul_pow, ← mul_pow]
    exact congrArg (fun r : ℂ ↦ r ^ s) eq

private def redraw (e : n = d * s) (h : b = a * s) : C(Space n a, Space d b) :=
  (quotient n a).lift (redRaw e b) (red_ok e h)

private lemma redraw_at (e : n = d * s) (h : b = a * s) (i : ZMod n) (z : Disk) :
    redraw e h (page n a i z) = page d b (reduce e (Multiplicative.ofAdd i)).toAdd z :=
  DFunLike.congr_fun ((quotient n a).lift_comp (redRaw e b) (red_ok e h)) (i, z)

private lemma redrawQ (e : n = d * s) (h : b = a * s) : IsQuotientMap (redraw e h) := by
  apply IsQuotientMap.of_surjective_continuous _ (redraw e h).continuous; intro y
  obtain ⟨⟨i, z⟩, rfl⟩ := (quotient d b).surjective y
  obtain ⟨j, hj⟩ := onto_reduce e (Multiplicative.ofAdd i)
  refine ⟨page n a j.toAdd z, ?_⟩; rw [redraw_at]
  change page d b (reduce e j).toAdd z = _; rw [hj]; rfl

private lemma root_group (e : n = d * s) :
    ∀ w : Circle, w ^ s = 1 → ∃ g : (reduce e).ker, root n g.val = w := by
  intro w hw; have hn : w ^ n = 1 := by rw [e, Nat.mul_comm, pow_mul, hw, one_pow]
  obtain ⟨g, hg⟩ := all_roots n w hn; refine ⟨⟨g, ?_⟩, hg⟩; change reduce e g = 1
  apply root_inj d; rw [root_reduce, hg, hw, map_one]

-- On the rim the ratio of two lifted angles is a root of unity; it singles out
-- the kernel translation even though individual page labels have disappeared.
private lemma orbit_iff (e : n = d * s) (h : b = a * s) (x y : Space n a) :
    redraw e h x = redraw e h y ↔ ∃ g : (reduce e).ker, g.val • y = x := by
  obtain ⟨⟨i, z⟩, rfl⟩ := (quotient n a).surjective x
  obtain ⟨⟨j, w⟩, rfl⟩ := (quotient n a).surjective y; let I' := Multiplicative.ofAdd i
  let J' := Multiplicative.ofAdd j
  change
    redraw e h (page n a i z) = redraw e h (page n a j w) ↔
      ∃ g : (reduce e).ker, g.val • page n a j w = page n a i z
  rw [redraw_at, redraw_at, page_eq]; constructor
  · rintro (⟨he, rfl⟩ | ⟨hz, hw, eq⟩)
    · have he' : reduce e I' = reduce e J' := Multiplicative.toAdd.injective he
      refine ⟨⟨I' * J'⁻¹, ?_⟩, ?_⟩
      · change reduce e (I' * J'⁻¹) = 1
        rw [map_mul, map_inv, he', mul_inv_cancel]
      · rw [act_page]
        change page n a ((i + -j) + j) z = page n a i z; rw [neg_add_cancel_right]
    · let u : Circle := ⟨z.val, by change dist z.val 0 = 1; rw [dist_zero_right, hz]⟩
      let v : Circle := ⟨w.val, by change dist w.val 0 = 1; rw [dist_zero_right, hw]⟩
      let A := root n I' * u ^ a; let B := root n J' * v ^ a
      have pe : A ^ s = B ^ s := by
        apply Subtype.ext
        change
          ((root n I' * u ^ a) ^ s : Circle).val =
            ((root n J' * v ^ a) ^ s : Circle).val
        rw [mul_pow, mul_pow, ← root_reduce e, ← root_reduce e, ← pow_mul, ← pow_mul, ←
          h]
        exact eq
      obtain ⟨g, hg⟩ := root_group e (A / B) (by rw [div_pow, pe]; exact div_self' _)
      refine ⟨g, ?_⟩; rw [act_page, page_eq]; right; refine ⟨hw, hz, ?_⟩
      have k : root n (g.val * J') * v ^ a = A := by
        rw [map_mul, mul_assoc, hg]
        exact div_mul_cancel ..
      exact congrArg Subtype.val k
  · rintro ⟨g, hg⟩; rw [act_page] at hg; have v := congrArg (redraw e h) hg
    rw [redraw_at, redraw_at] at v
    change
      page d b (reduce e (g.val * J')).toAdd w = page d b (reduce e I').toAdd z at v
    rw [map_mul, show reduce e g.val = 1 from g.property, one_mul] at v
    exact (page_eq d b ..).mp v.symm

private lemma redrawCover (e : n = d * s) (h : b = a * s) :
    IsQuotientCoveringMap (redraw e h) (reduce e).ker := by
  let _ : ContinuousConstSMul (reduce e).ker (Space n a) :=
    ⟨fun g ↦ (shiftPages n a g.val).continuous⟩
  let _ : IsCancelSMul (reduce e).ker (Space n a) :=
    ⟨fun x y z hxy ↦ Subtype.ext (IsCancelSMul.right_cancel x.val y.val z hxy)⟩
  apply (redrawQ e h).isQuotientCoveringMap_of_properlyDiscontinuousSMul; intro x y
  exact orbit_iff e h x y

private def kernelEquiv [NeZero s] (e : n = d * s) : Cyc s ≃* (reduce e).ker := by
  let f (g : Cyc s) := (root_group e _ (root_pow s g)).choose
  have val (g : Cyc s) : root n (f g).val = root s g :=
    (root_group e _ (root_pow s g)).choose_spec
  let F : Cyc s →* (reduce e).ker :=
    { toFun := f,
      map_one' := by
        apply Subtype.ext; apply root_inj n
        change root n (f 1).val = root n 1; rw [val, map_one, map_one],
      map_mul' := by
        intro x y; apply Subtype.ext; apply root_inj n
        change root n (f (x * y)).val = root n ((f x).val * (f y).val)
        rw [val, map_mul, map_mul, val, val] }
  apply MulEquiv.ofBijective F; constructor
  · intro g j eq; have eq0 : f g = f j := eq; apply root_inj s
    exact
      ((val g).symm.trans (congrArg (fun t : (reduce e).ker ↦ root n t.val) eq0)).trans
        (val j)
  · intro y
    have h : root n y.val ^ s = 1 := by
      rw [← root_reduce e, show reduce e y.val = 1 from y.property, map_one]
    obtain ⟨g, hg⟩ := all_roots s _ h
    exact ⟨g, Subtype.ext (root_inj n ((val g).trans hg))⟩

private lemma fullCover {m r k : ℕ} [NeZero m] (h : k = r * m) :
    IsQuotientCoveringMap (redraw (one_mul m).symm h) (Cyc m) := by
  apply (redrawQ (one_mul m).symm h).isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro x y; rw [orbit_iff]; constructor
  · rintro ⟨g, e⟩; exact ⟨g.val, e⟩
  · rintro ⟨g, e⟩; exact ⟨⟨g, Subsingleton.elim _ _⟩, e⟩

variable (d k : ℕ) [NeZero d] [NeZero k]

/-- The continuous map from $d$ disks attached with degree $k$ to one disk attached with degree
$dk$ that forgets the page label: it sends `page d k i z` to `page 1 (d * k) 0 z`. -/
def lower : C(Space d k, Space 1 (d * k)) :=
  redraw (one_mul d).symm (Nat.mul_comm d k)

/-- The continuous map from the book of $dk$ disks to $d$ disks attached with degree $k$ that
reduces the page label modulo $d$: it sends `page (d * k) 1 i z` to `page d k (i mod d) z`. -/
def upper : C(Space (d * k) 1, Space d k) :=
  redraw (show d * k = d * k from rfl) (one_mul k).symm

/-- The continuous map from the book of $n$ disks to one disk attached with degree $n$ that
forgets the page label: it sends `page n 1 i z` to `page 1 n 0 z`. -/
def projection (n : ℕ) [NeZero n] : C(Space n 1, Space 1 n) :=
  redraw (one_mul n).symm (one_mul n).symm

lemma projection_page (n : ℕ) [NeZero n] (i : ZMod n) (z : Disk) :
    projection n (page n 1 i z) = page 1 n 0 z := by
  unfold projection
  rw [redraw_at, Subsingleton.elim (reduce _ _).toAdd (0 : ZMod 1)]

omit [NeZero k] in
lemma lower_page (i : ZMod d) (z : Disk) :
    lower d k (page d k i z) = page 1 (d * k) 0 z := by
  unfold lower
  rw [redraw_at, Subsingleton.elim (reduce _ _).toAdd (0 : ZMod 1)]

lemma upper_page (i : ZMod (d * k)) (z : Disk) :
    upper d k (page (d * k) 1 i z) =
      page d k ((ZMod.castHom (show d ∣ d * k from dvd_mul_right ..) (ZMod d)) i) z :=
  redraw_at ..

lemma tower : (lower d k).comp (upper d k) = projection (d * k) := by
  apply ContinuousMap.ext; intro x
  obtain ⟨⟨i, z⟩, rfl⟩ := (quotient (d * k) 1).surjective x
  change lower d k (upper d k (page (d * k) 1 i z)) = projection (d * k) (page _ _ i z)
  rw [upper_page, lower_page, projection_page]

lemma regular (n : ℕ) [NeZero n] : IsQuotientCoveringMap (projection n) (Cyc n) :=
  fullCover (one_mul n).symm

omit [NeZero k] in
lemma lower_regular : IsQuotientCoveringMap (lower d k) (Cyc d) :=
  fullCover (Nat.mul_comm d k)

private def kernelGroup :=
  (reduce (s := k) (show d * k = d * k from rfl)).ker

private lemma upper_regular : IsQuotientCoveringMap (upper d k) (kernelGroup d k) :=
  redrawCover (show d * k = d * k from rfl) (one_mul k).symm

private lemma degree {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] {f : X → Y} (hf : IsQuotientCoveringMap f G) (y : Y) :
    Nat.card (f ⁻¹' { y }) = Nat.card G := by
  obtain ⟨x, e⟩ := hf.surjective y
  exact Nat.card_congr (hf.fiberEquivGroup ⟨x, e⟩)

/-- **The two intermediate maps are coverings with $k$ and $d$ sheets.**

For $d,k>0$, `upper d k` and `lower d k` are covering maps; every fibre of `upper d k` has
exactly $k$ points and every fibre of `lower d k` has exactly $d$ points.

Source: Derived here. The universal cover that these maps factor follows A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma intermediate :
    IsCoveringMap (upper d k) ∧
      IsCoveringMap (lower d k) ∧
        (∀ x, Nat.card ((upper d k) ⁻¹' { x }) = k) ∧
          (∀ x, Nat.card ((lower d k) ⁻¹' { x }) = d) := by
  refine
    ⟨(upper_regular d k).isCoveringMap, (lower_regular d k).isCoveringMap, fun x ↦ ?_,
      fun x ↦ ?_⟩
  · rw [degree (upper_regular d k)]; unfold kernelGroup
    rw [Nat.card_congr (kernelEquiv (d := d) (s := k) rfl).symm.toEquiv]
    exact Nat.card_zmod k
  · rw [degree (lower_regular d k)]; exact Nat.card_zmod d

/-- **The universal cover of the cyclic presentation complex is a book of disks.**

For every positive $n$, the projection from the book of $n$ disks to the circle with a disk
attached by the $n$th power map is a quotient covering by the cyclic group of order $n$. Its
total space is simply connected and every fibre has exactly $n$ points.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition (PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma universal (n : ℕ) [NeZero n] :
    IsQuotientCoveringMap (projection n) (Cyc n) ∧
      SimplyConnectedSpace (Space n 1) ∧ ∀ y, Nat.card ((projection n) ⁻¹' { y }) = n :=
  ⟨regular n, bookSC n, fun y ↦ (degree (regular n) y).trans (Nat.card_zmod n)⟩

private def asDeck {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] {f : X → Y} (hf : IsQuotientCoveringMap f G) [PreconnectedSpace X]
    (x : X) : G ≃* deck f := by
  let _ := hf.toContinuousConstSMul
  let F : G →* deck f :=
    { toFun := fun g ↦ ⟨Homeomorph.smul g, funext (fun z ↦ hf.map_smul g (e := z))⟩,
      map_one' := by apply Subtype.ext; apply Homeomorph.ext; exact one_smul G,
      map_mul' := by
        intro g h; apply Subtype.ext; apply Homeomorph.ext
        exact mul_smul g h }
  apply MulEquiv.ofBijective F; constructor
  · intro g h eq
    exact hf.isCancelSMul.right_cancel g h x (congrArg (fun v : deck f ↦ v • x) eq)
  · intro v; obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp (deck.proj_smul v x)
    exact ⟨g, hf.isCoveringMap.deck_eq_of_smul_eq (e := x) hg⟩

private lemma asDeck_act {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [MulAction G X] {f : X → Y} (hf : IsQuotientCoveringMap f G)
    [PreconnectedSpace X] (x y : X) (g : G) : asDeck hf x g • y = g • y := by rfl

/-- The isomorphism from the cyclic group of order $n$ onto the deck group of `projection n`
that sends $g$ to the deck transformation acting by `shiftPages n 1 g`. -/
def deckGroup (n : ℕ) [NeZero n] : Cyc n ≃* deck (projection n) :=
  asDeck (regular n) (rim n 1 1)

/-- The isomorphism from the cyclic group of order $d$ onto the deck group of `lower d k` that
sends $g$ to the deck transformation acting by `shiftPages d k g`. -/
def lowerDeck : Cyc d ≃* deck (lower d k) :=
  asDeck (lower_regular d k) (rim d k 1)

/-- The isomorphism from the cyclic group of order $k$ onto the deck group of `upper d k`. It
sends $g$ to the deck transformation that shifts page labels by the element of $\mathbb Z/dk$
in the kernel of reduction modulo $d$ whose image under `ZMod.toCircle` is that of $g$. -/
def upperDeck : Cyc k ≃* deck (upper d k) :=
  (kernelEquiv (d := d) (s := k) rfl).trans
    (asDeck (upper_regular d k) (rim (d * k) 1 1))

/-- **The fundamental group of the cyclic presentation complex at every basepoint.**

The circle with a disk attached by the positive $n$th power map has fundamental group
isomorphic to the cyclic group of order $n$ at every point.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition (PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
def fundamental (n : ℕ) [NeZero n] (y : Space 1 n) :
    FundamentalGroup (Space 1 n) y ≃* Cyc n :=
  ((regular n).fundamentalGroupEquiv
        ⟨((regular n).surjective y).choose,
          ((regular n).surjective y).choose_spec⟩).trans
    (MulEquiv.inv' (Cyc n)).symm

/-- **The fundamental group of the intermediate cyclic disk cover.**

For $d,k>0$, the intermediate space of $d$ disks attached to a single circle with boundary
degree $k$ has cyclic fundamental group of order $k$ at every point.

Source: Derived here for the intermediate covers of the disk book in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
def intermediateGroup (y : Space d k) : FundamentalGroup (Space d k) y ≃* Cyc k :=
  ((upper_regular d k).fundamentalGroupEquiv
        ⟨((upper_regular d k).surjective y).choose,
          ((upper_regular d k).surjective y).choose_spec⟩).trans
    ((MulEquiv.inv' (kernelGroup d k)).symm.trans
      (kernelEquiv (d := d) (s := k) rfl).symm)

/-- **The full cyclic deck group shifts pages and rotates their disk coordinates.**

For the $n$-disk universal book, the deck transformation with index $g$ sends the point $z$ on
page $j$ to the point obtained by multiplying $z$ by the circle character of $g$ on page
$g+j$. For $g=1$ this is a positive rotation by $2\pi/n$ on the entire closed disk.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition (PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma permute (n : ℕ) [NeZero n] (g j : ZMod n) (z : Disk) :
    deckGroup n (Multiplicative.ofAdd g) • disk n 1 j z =
      disk n 1 (g + j) (rotate (ZMod.toCircle g) z) :=
  by
  change asDeck (regular n) _ _ • _ = _
  rw [asDeck_act, disk_one_chart, act_page, disk_one_chart, AddChar.map_add_eq_mul]
  apply congrArg (page n 1 (g + j)); apply Subtype.ext
  change (((ZMod.toCircle j)⁻¹ : Circle) : ℂ) * z.val =
    (((ZMod.toCircle g * ZMod.toCircle j)⁻¹ : Circle) : ℂ) * ((ZMod.toCircle g : ℂ) * z.val)
  rw [← mul_assoc, ← Circle.coe_mul, mul_inv_rev, inv_mul_cancel_right]

lemma rim_action (g : ZMod d) (z : Circle) :
    lowerDeck d k (Multiplicative.ofAdd g) • rim d k z = rim d k (ZMod.toCircle g * z) :=
  by
  obtain ⟨u, rfl⟩ := (Circle.isQuotientCoveringMap_npow k).surjective z
  change asDeck (lower_regular d k) _ _ • _ = _
  rw [asDeck_act, ← disk_rim d k (0 : ZMod d), first_chart, act_page, rim_page]
  change rim d k (ZMod.toCircle (g + 0) * u ^ k) = _; rw [add_zero]

lemma universal_rim_action (n : ℕ) [NeZero n] (g : ZMod n) (z : Circle) :
    deckGroup n (Multiplicative.ofAdd g) • rim n 1 z = rim n 1 (ZMod.toCircle g * z) :=
  by
  change asDeck (regular n) _ _ • _ = _
  rw [asDeck_act, ← pow_one z, ← disk_rim n 1 (0 : ZMod n), first_chart, act_page,
    rim_page, pow_one]
  change rim n 1 (ZMod.toCircle (g + 0) * z) = _; rw [add_zero]

lemma projection_disk (n : ℕ) [NeZero n] (j : ZMod n) (z : Disk) :
    projection n (disk n 1 j z) = disk 1 n 0 (rotate (ZMod.toCircle j)⁻¹ z) := by
  rw [disk_one_chart, projection_page, first_chart]

lemma projection_rim (n : ℕ) [NeZero n] (z : Circle) :
    projection n (rim n 1 z) = rim 1 n (z ^ n) := by
  rw [← pow_one z, ← disk_rim n 1 (0 : ZMod n), first_chart, projection_page, rim_page]
  simp

lemma lower_rim (z : Circle) : lower d k (rim d k z) = rim 1 (d * k) (z ^ d) := by
  obtain ⟨u, rfl⟩ := (Circle.isQuotientCoveringMap_npow k).surjective z
  rw [← disk_rim d k (0 : ZMod d), first_chart, lower_page, rim_page]
  simp [← pow_mul, Nat.mul_comm]

lemma upper_rim (z : Circle) : upper d k (rim (d * k) 1 z) = rim d k (z ^ k) := by
  rw [← pow_one z, ← disk_rim (d * k) 1 (0 : ZMod (d * k)), first_chart, upper_page,
    rim_page]
  simp

lemma unit_rotation (n : ℕ) [NeZero n] :
    (ZMod.toCircle (1 : ZMod n) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) := by
  simpa using ZMod.toCircle_natCast (N := n) 1

lemma book_page_embedding (n : ℕ) [NeZero n] (i : ZMod n) : IsEmbedding (disk n 1 i) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap (diskC ..)
      (fun _ _ h ↦ ((book_contact n ..).mp h).1) (diskC n 1 i).isClosedMap).isEmbedding

/-- **Every positive divisor gives a covering through disks attached by a power map.**

If $d$ divides positive $n$, the universal projection factors through the space of $d$ disks
attached with degree $n/d$. Both factors are coverings: the upper map has $n/d$ sheets, and
the lower map has $d$ sheets.

Source: Derived here for the intermediate covers of the disk book in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma divisor_tower (n d : ℕ) [NeZero n] [NeZero d] (h : d ∣ n) :
    ∃ (U : C(Space n 1, Space d (n / d))) (L : C(Space d (n / d), Space 1 n)),
      L.comp U = projection n ∧
        IsCoveringMap U ∧
          IsCoveringMap L ∧
            (∀ x, Nat.card (U ⁻¹' { x }) = n / d) ∧ (∀ x, Nat.card (L ⁻¹' { x }) = d) :=
  by
  obtain ⟨k, rfl⟩ := h
  let _ : NeZero k := ⟨fun hk ↦ NeZero.ne (d * k) (by rw [hk, mul_zero])⟩
  rw [Nat.mul_div_cancel_left _ (NeZero.pos d)]
  exact ⟨upper d k, lower d k, tower d k, intermediate d k⟩

lemma generator_order (n : ℕ) [NeZero n] :
    orderOf (deckGroup n (Multiplicative.ofAdd (1 : ZMod n))) = n :=
  ((deckGroup n).orderOf_eq _).trans (ZMod.addOrderOf_one n)

/-- **The two maps of an intermediate disk-book tower on their common circles.**

For $n=dk$, the upper map sends the shared rim coordinate $z$ to $z^k$; the lower map sends
its shared rim coordinate $z$ to $z^d$.

Source: Derived here for the intermediate covers of the disk book in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma rim_tower (z : Circle) :
    upper d k (rim (d * k) 1 z) = rim d k (z ^ k) ∧
      lower d k (rim d k z) = rim 1 (d * k) (z ^ d) :=
  ⟨upper_rim d k z, lower_rim d k z⟩

/-- **Attaching one disk to a circle by the power map.**

Let $n$ be positive. A continuous map on the circle and a continuous map on the closed disk
extend uniquely to the cyclic presentation space provided that the disk map on its boundary
equals the circle map after $z\mapsto z^n$. Both given maps are preserved pointwise.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition (PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma attachment (n : ℕ) [NeZero n] {Y : Type*} [TopologicalSpace Y] (f : C(Circle, Y))
    (g : C(Disk, Y)) (h : ∀ z : Circle, g (edge z) = f (z ^ n)) :
    ∃! F : C(Space 1 n, Y),
      (∀ z : Disk, F (disk 1 n 0 z) = g z) ∧ ∀ z, F (rim 1 n z) = f z := by
  obtain ⟨F, ⟨a, b⟩, uniq⟩ := attach 1 n f (fun _ ↦ g) (fun _ ↦ h)
  refine ⟨F, ⟨a 0, b⟩, ?_⟩; rintro L ⟨c, hc⟩; apply uniq _; refine ⟨?_, hc⟩
  intro i; rw [Subsingleton.elim i 0]; exact c

end CyclicDiskBook
