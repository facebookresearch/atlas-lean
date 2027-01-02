/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Homotopy.HSpaces
public import MathlibExt.Topology.Homotopy.HomotopyGroupBasedHomotopy
public import Mathlib.Algebra.Free
public import Mathlib.Topology.Algebra.Group.ZPow
import MathlibExt.Topology.Homotopy.HomotopyGroupFunctor

/-!
# Pointwise H-space multiplication in positive homotopy groups

Interchange holds on cubical representatives. The unit laws only hold after passing to
homotopy classes. No associativity assumption on the H-space multiplication is needed.
-/

public noncomputable section
open ContinuousMap GenLoop HomotopyGroup
open scoped Topology Topology.Homotopy unitInterval HSpaces

namespace HSpace.Cubical

variable {N X Y : Type*} [TopologicalSpace X] [HSpace X] [TopologicalSpace Y]
local notation "e" => (HSpace.e : X)

/- Pointwise multiplication preserves the boundary because the product of the two units is
strictly the unit, even though a product with just one unit need not equal the other point. -/
def pointwise (p q : Ω^ N X e) : Ω^ N X e :=
  ⟨HSpace.hmul.comp (p.val.prodMk q.val), fun t ht ↦ by
    change (p t ⋀ q t) = e; rw [GenLoop.boundary p t ht, GenLoop.boundary q t ht, HSpace.hmul_e_e]⟩

@[simp] theorem pointwise_apply (p q : Ω^ N X e) (t : I^N) :
    pointwise p q t = (p t ⋀ q t) := by rfl

private lemma compatible {p q p' q' : Ω^ N X e} (hp : GenLoop.Homotopic p p')
    (hq : GenLoop.Homotopic q q') :
    GenLoop.Homotopic (pointwise p q) (pointwise p' q') := by
  obtain ⟨A⟩ := hp; obtain ⟨B⟩ := hq
  refine ⟨⟨(Homotopy.refl HSpace.hmul).comp (A.toHomotopy.prodMk B.toHomotopy), ?_⟩⟩
  intro s t ht
  change (A (s, t) ⋀ B (s, t)) = (p t ⋀ q t)
  rw [A.eq_fst s ht, B.eq_fst s ht]; rfl

private def combine : HomotopyGroup N X e → HomotopyGroup N X e → HomotopyGroup N X e :=
  Quotient.map₂ (pointwise (X := X) (N := N)) (fun _ _ hp _ _ hq ↦ compatible hp hq)

/-- **Pointwise H-space multiplication interchanges with cubical concatenation.**
Multiplying two concatenated pairs of based cubes pointwise is the same cubical map as
concatenating the two pointwise products, using the same coordinate on both sides. This
is an equality on representatives, before imposing any homotopy relation.

Source: Derived for the group operation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 3, p. 358. -/
theorem interchange [DecidableEq N] (i : N) (a b c d : Ω^ N X e) :
    pointwise (transAt i a b) (transAt i c d) = transAt i (pointwise a c) (pointwise b d) := by
  ext t; simp only [pointwise_apply, transAt, GenLoop.coe_copy]; split_ifs <;> rfl

variable [DecidableEq N] [Nonempty N]

private theorem unit_laws : EckmannHilton.IsUnital (@combine N X _ _) 1 where
  left_id := by
    rintro ⟨p⟩
    let u := HSpace.hmul.comp ((ContinuousMap.const X e).prodMk (.id X))
    have h := congrFun (HomotopyGroup.mapOfEq_eq_of_homotopicRel (N := N)
      ⟨HSpace.eHmul⟩ (show u e = e from HSpace.hmul_e_e) rfl) (⟦p⟧ : HomotopyGroup N X e)
    exact h.trans (congrFun HomotopyGroup.mapOfEq_id _)
  right_id := by
    rintro ⟨p⟩
    let u := HSpace.hmul.comp ((ContinuousMap.id X).prodMk (.const X e))
    have h := congrFun (HomotopyGroup.mapOfEq_eq_of_homotopicRel (N := N)
      ⟨HSpace.hmulE⟩ (show u e = e from HSpace.hmul_e_e) rfl) (⟦p⟧ : HomotopyGroup N X e)
    exact h.trans (congrFun HomotopyGroup.mapOfEq_id _)

private theorem distribute (a b c d : HomotopyGroup N X e) :
    combine (a * b) (c * d) = combine a c * combine b d := by
  rcases a, b, c, d with ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩
  let i := Classical.arbitrary N
  -- The native group law uses endomorphism composition, hence the reversed pair in
  -- each `transAt`. Both reversals are required for the interchange identity.
  have ab := HomotopyGroup.mul_spec (i := i) (p := a) (q := b)
  have cd := HomotopyGroup.mul_spec (i := i) (p := c) (q := d)
  refine (congrArg₂ combine ab cd).trans ?_
  exact (congrArg (fun r : Ω^ N X e ↦ (⟦r⟧ : HomotopyGroup N X e)) (interchange i b a d c)).trans
    (HomotopyGroup.mul_spec (i := i) (p := pointwise a c) (q := pointwise b d)).symm

/-- **The product of based cube classes is represented by pointwise H-space multiplication.**
Let $X$ be an H-space with marked unit $e$. For cubes $p,q$ taking their boundary to $e$,
the existing product in each positive homotopy group is represented by the cube
$t\mapsto\mu(p(t),q(t))$. The two unit laws for $X$ need only hold by homotopies fixing
$e$. No associativity, commutativity, or inverse operation on $X$ is assumed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 3, p. 358. The proof also allows any nonempty cube index type. -/
theorem product (p q : Ω^ N X e) : (⟦pointwise p q⟧ : HomotopyGroup N X e) =
    ((· * ·) : HomotopyGroup N X e → HomotopyGroup N X e → HomotopyGroup N X e) ⟦p⟧ ⟦q⟧ :=
  congrFun₂ (EckmannHilton.mul unit_laws EckmannHilton.MulOneClass.isUnital distribute) ⟦p⟧ ⟦q⟧

theorem commute (a b : HomotopyGroup N X e) : Commute a b :=
  (EckmannHilton.mul_comm unit_laws EckmannHilton.MulOneClass.isUnital distribute).comm a b

/-- **The fundamental group of an H-space at its unit is abelian.**
Any two ordinary loop classes at the marked unit commute under fundamental-group
multiplication. Unlike the ordinary two-coordinate argument for higher homotopy groups,
this one works in dimension one: the second operation comes from the target H-space.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.C, Exercise 5, p. 291. Here it follows from the pointwise product formula posed
in §4.1, Exercise 3, p. 358. -/
theorem fundamental_commute (a b : FundamentalGroup X e) : Commute a b := by
  let E := HomotopyGroup.pi1MulEquivFundamentalGroup (x := e)
  obtain ⟨p, rfl⟩ := E.surjective a; obtain ⟨q, rfl⟩ := E.surjective b
  exact (commute p q).map E

variable {y : Y}
/-- **The pointwise product of two based maps induces the product of their homotopy classes.**
For two maps from a pointed space to an H-space taking the source mark to the unit,
the map $u\mapsto\mu(f(u),g(u))$ sends each positive homotopy class $a$ to
$f_*(a)g_*(a)$. Neither input map needs to preserve any multiplication.

Source: Derived for the operation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 3, p. 358. -/
theorem induced_product (f g : C(Y, X)) (hf : f y = e) (hg : g y = e) (a : HomotopyGroup N Y y) :
    HomotopyGroup.mapOfEq (HSpace.hmul.comp (f.prodMk g)) (by
      change (f y ⋀ g y) = e; rw [hf, hg, HSpace.hmul_e_e]) a =
      HomotopyGroup.mapOfEq f hf a * HomotopyGroup.mapOfEq g hg a := by
  induction a using Quotient.inductionOn with
  | _ p => exact product (GenLoop.mapOfEq f hf p) (GenLoop.mapOfEq g hg p)

variable {ι : Type*}

/- Evaluate a fully bracketed word in a family of maps, without giving the space a Mul
instance that might conflict with a genuine multiplication already carried by the target. -/
def wordMap (f : ι → C(Y, X)) (w : FreeMagma ι) : C(Y, X) :=
  letI : Mul C(Y, X) := ⟨fun g h ↦ HSpace.hmul.comp (g.prodMk h)⟩
  FreeMagma.lift f w

@[simp] theorem wordMap_leaf (f : ι → C(Y, X)) (i : ι) (z : Y) :
    wordMap f (.of i) z = f i z := by rfl

@[simp] theorem wordMap_branch (f : ι → C(Y, X)) (u v : FreeMagma ι) (z : Y) :
    wordMap f (u * v) z = (wordMap f u z ⋀ wordMap f v z) := by rfl

theorem word_base (f : ι → C(Y, X)) (hf : ∀ i, f i y = e) (w : FreeMagma ι) :
    wordMap f w y = e := by
  induction w using FreeMagma.recOnMul with
  | ih1 i => exact hf i
  | ih2 a b ha hb => change (wordMap f a y ⋀ wordMap f b y) = e; rw [ha, hb, HSpace.hmul_e_e]

/-- **A bracketed word of based maps evaluates as the same word on positive homotopy groups.**
Evaluate a tree of binary H-space products of maps into $X$, all taking a common basepoint
to the unit. Its induced map on a class evaluates precisely that tree of induced classes in
the existing homotopy group. In particular the target maps need not obey associativity:
only the evaluation on homotopy classes uses the group law.

Source: Derived from the operation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 3, p. 358. The statement for arbitrary bracketed words is derived here. -/
theorem word_read (f : ι → C(Y, X)) (hf : ∀ i, f i y = e) (w : FreeMagma ι)
    (a : HomotopyGroup N Y y) : HomotopyGroup.mapOfEq (wordMap f w) (word_base f hf w) a =
      FreeMagma.lift (fun i ↦ HomotopyGroup.mapOfEq (f i) (hf i) a) w := by
  induction w using FreeMagma.recOnMul with
  | ih1 i => rfl
  | ih2 u v hu hv =>
    have step := induced_product (wordMap f u) (wordMap f v)
      (word_base f hf u) (word_base f hf v) a
    exact step.trans
      ((congrArg₂ (· * ·) hu hv).trans (map_mul _ u v).symm)

/-- **A bracketed H-space power acts by its leaf count in every positive homotopy degree.**
Starting with one copy of $x$ at each leaf, use H-space multiplication at every internal
node of a binary tree. The resulting self-map induces the power $a\mapsto a^k$ on homotopy
groups at the unit, where $k$ is the number of leaves. Different bracketings with the same
number of leaves therefore have identical induced maps, without asserting the self-maps
are equal or homotopic on the whole space. The tree has at least one leaf.

Source: Derived from the description posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 3, p. 358; the exponent and independence of brackets are derived here. -/
theorem power_read (w : FreeMagma Unit) (a : HomotopyGroup N X e) :
    HomotopyGroup.mapOfEq (wordMap (fun _ ↦ ContinuousMap.id X) w)
      (word_base _ (fun _ ↦ rfl) w) a = a ^ w.length := by
  refine (word_read (fun _ : Unit ↦ ContinuousMap.id X) (fun _ ↦ rfl) w a).trans ?_
  induction w using FreeMagma.recOnMul with
  | ih1 i =>
    rw [show (FreeMagma.of i).length = 1 by rfl, pow_one]
    exact congrFun (HomotopyGroup.mapOfEq_id (N := N) (x := e)) a
  | ih2 u v hu hv =>
    exact (map_mul _ u v).trans ((congrArg₂ (· * ·) hu hv).trans (pow_add a _ _).symm)

theorem fundamental_power (w : FreeMagma Unit) (a : FundamentalGroup X e) :
    FundamentalGroup.mapOfEq (wordMap (fun _ ↦ ContinuousMap.id X) w)
      (word_base _ (fun _ ↦ rfl) w) a = a ^ w.length := by
  let E := HomotopyGroup.pi1MulEquivFundamentalGroup (x := e)
  obtain ⟨p, rfl⟩ := E.surjective a
  exact (HomotopyGroup.pi1MulEquivFundamentalGroup_mapOfEq _ _ p).symm.trans
    ((congrArg E (power_read w p)).trans (map_pow E p _))

section Group
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev powMap (k : ℤ) : C(G, G) := ⟨fun x ↦ x ^ k, continuous_zpow k⟩
private lemma fixes (k : ℤ) : powMap k (1 : G) = 1 := one_zpow k

/-- **Signed powers on a topological group induce the same powers on its homotopy groups.**
For any integer $k$, the continuous map $x\mapsto x^k$ sends every positive-dimensional
based homotopy class $a$ at the identity to $a^k$. In particular inversion induces
inversion. The topological group itself need not be commutative, and its power map need
not be a group homomorphism.

Source: Derived for topological groups from the operation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 3, p. 358. -/
theorem signed_power (k : ℤ) (a : HomotopyGroup N G 1) :
    HomotopyGroup.mapOfEq (⟨fun x ↦ x ^ k, continuous_zpow k⟩ : C(G, G)) (one_zpow k) a =
      a ^ k := by
  let F (i : ℤ) := HomotopyGroup.mapOfEq (powMap i) (fixes i) a
  have step (i : ℤ) : F (i + 1) = F i * a := by
    have eq : powMap (G := G) (i + 1) =
        HSpace.hmul.comp ((powMap i).prodMk (ContinuousMap.id G)) := by
      ext x; exact zpow_add_one x i
    have h := induced_product (powMap i) (ContinuousMap.id G) (fixes i) (rfl : (1 : G) = 1) a
    have ht := (HomotopyRel.refl (powMap (G := G) (i + 1)) {(1 : G)}).cast rfl eq
    exact (congrFun (mapOfEq_eq_of_homotopicRel ⟨ht⟩ (fixes _) _) a).trans
      (h.trans (congrArg (F i * ·) (congrFun (mapOfEq_id (x := (1 : G))) a)))
  change F k = _
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero]; induction a using Quotient.inductionOn with | _ u =>
      change (⟦GenLoop.mapOfEq (powMap 0) (fixes 0) u⟧ : HomotopyGroup N G 1) = ⟦GenLoop.const⟧
      exact congrArg (fun p : Ω^ N G 1 ↦ (⟦p⟧ : HomotopyGroup N G 1))
        (GenLoop.ext _ _ fun t ↦ zpow_zero (u t))
  | succ n ih => rw [step, ih, zpow_add_one]
  | pred n ih =>
    apply mul_right_cancel (b := a)
    rw [← step, sub_add_cancel, ih, ← zpow_add_one, sub_add_cancel]

end Group

end HSpace.Cubical
