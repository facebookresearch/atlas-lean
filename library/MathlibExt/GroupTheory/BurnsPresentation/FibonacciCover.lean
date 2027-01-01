/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import MathlibExt.GroupTheory.BurnsPresentation.CoverCertificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The nine-step Fibonacci presentation

The two relators identify the ninth consecutive pair with the starting pair. Lifting right
steps to permutations with a second coordinate integrates edge labels satisfying these
relators. The commutator reverses at each step, giving a constraint on the two relator errors.
-/

namespace BurnsPresentation

open PresentedGroup Equiv

variable {G : Type} [Group G]

/-- The consecutive pair after `n` Fibonacci substitutions. -/
@[expose] public def fib (p : G × G) : ℕ → G × G
  | 0 => p
  | n + 1 => let t := fib p n; (t.2, t.1 * t.2)

private theorem map_fib {H : Type} [Group H] (φ : G →* H) (p : G × G) (n : ℕ) :
    Prod.map φ φ (fib p n) = fib (Prod.map φ φ p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fib, fib, ← ih]
    simp only [Prod.map, map_mul]

private def freePair : FreeGroup Bool × FreeGroup Bool :=
  (FreeGroup.of false, FreeGroup.of true)

/-- The two periodicity relators of the Fibonacci group `F(2,9)`. -/
public def relations : Set (FreeGroup Bool) :=
  {(fib freePair 9).1 * freePair.1⁻¹, (fib freePair 9).2 * freePair.2⁻¹}

/-- The Fibonacci group `F(2,9)` with the first two generators retained. -/
public abbrev F := PresentedGroup relations

/-- The first Fibonacci generator. -/
@[expose] public def x : F := of false

/-- The second Fibonacci generator. -/
@[expose] public def y : F := of true

/-- The consecutive pair returns to the two generators at step nine. -/
public theorem periodic : fib (x, y) 9 = (x, y) := by
  have e := map_fib (mk relations) freePair 9
  refine e.symm.trans (Prod.ext ?_ ?_)
  · exact mk_eq_mk_of_mul_inv_mem (Set.mem_insert _ _)
  · exact mk_eq_mk_of_mul_inv_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Any pair with this period defines a homomorphism out of the presentation. -/
public theorem extend (a b : G) (h : fib (a, b) 9 = (a, b)) :
    ∃ φ : F →* G, φ x = a ∧ φ y = b := by
  let f : Bool → G := fun i => if i then b else a
  have e : Prod.map (FreeGroup.lift f) (FreeGroup.lift f) (fib freePair 9) = (a, b) := by
    rw [map_fib]
    simpa [freePair, Prod.map, f] using h
  have hr : ∀ r ∈ relations, FreeGroup.lift f r = 1 := by
    rintro r (rfl | hr)
    · rw [map_mul, map_inv, mul_inv_eq_one]
      exact (congrArg Prod.fst e).trans (FreeGroup.lift_apply_of (f := f) (x := false)).symm
    · obtain rfl := Set.mem_singleton_iff.mp hr
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact (congrArg Prod.snd e).trans (FreeGroup.lift_apply_of (f := f) (x := true)).symm
  exact ⟨toGroup hr, toGroup.of hr, toGroup.of hr⟩

/-- By `PresentedGroup.generated_by`, a subgroup containing `x` and `y` contains every
Fibonacci group element. -/
public theorem generate (S : Subgroup F) (hx : x ∈ S) (hy : y ∈ S) (g : F) : g ∈ S := by
  apply generated_by relations S _ g
  rintro (_ | _)
  · exact hx
  · exact hy

/-- The substitution `x ↦ y`, `y ↦ xy` gives a permutation of period dividing nine. -/
public theorem shift : ∃ s : Perm F, s ^ 9 = 1 ∧ s x = y ∧ s y = x * y ∧
    ∀ u v, s (u * v) = s u * s v := by
  have hs (n : ℕ) : fib (y, x * y) n = fib (x, y) (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fib, ih]; rfl
  obtain ⟨φ, hx, hy⟩ := extend y (x * y) (by rw [hs, fib, periodic])
  let s : Monoid.End F := φ
  change s x = y at hx
  change s y = x * y at hy
  have e (n : ℕ) : ((s ^ n) x, (s ^ n) y) = fib (x, y) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, fib, ← ih]; simp [hx, hy]
  have h : s ^ 9 = 1 := by
    have he := (e 9).trans periodic
    apply PresentedGroup.ext
    rintro (_ | _)
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  let a : Perm F := ⟨s, (s ^ 8 : Monoid.End F), fun u => DFunLike.congr_fun
    (show s ^ 8 * s = 1 by rw [← pow_succ, h]) u,
    fun u => DFunLike.congr_fun (show s * s ^ 8 = 1 by rw [← pow_succ', h]) u⟩
  refine ⟨a, ?_, hx, hy, map_mul s⟩
  have ha (n : ℕ) (u : F) : (a ^ n) u = (s ^ n) u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, ih]; rfl
  exact Perm.ext fun u => (ha 9 u).trans (DFunLike.congr_fun h u)

/-- The commutator of the generators. -/
@[expose] public def c : F := x * y * x⁻¹ * y⁻¹

private theorem alternate (n : ℕ) :
    let p := fib (x, y) n
    p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = if n % 2 = 0 then c else c⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (a b : F) : b * (a * b) * b⁻¹ * (a * b)⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ := by group
    simp only [fib, step, ih]
    split <;> split <;> first | rfl | omega

/-- The commutator is its own inverse since the period is odd. -/
public theorem cc : c * c = 1 := by
  have h := alternate 9
  rw [periodic] at h
  have e : c = c⁻¹ := h
  exact mul_eq_one_iff_eq_inv.mpr e

/-- Left multiplication by the commutator interchanges the two length-two paths. -/
public theorem swap (n : ℕ) :
    let p := fib (x, y) n
    c * (p.2 * p.1) = p.1 * p.2 := by
  have h := alternate n
  simp only [← (mul_eq_one_iff_eq_inv.mp cc), ite_self] at h
  dsimp only at h ⊢
  rw [← h]
  group

/-- Functions on the Fibonacci group, with coefficients in the field of five elements. -/
public abbrev V := F → K

/-- Labels on the two right edges out of each vertex. -/
public abbrev D := V × V

/-- Right translation on functions. -/
@[expose] public def R (u : F) : V →ₗ[K] V := LinearMap.funLeft K K (· * u)

/-- Gradients for a pair of right steps. -/
@[expose] public def grad (p : F × F) : V →ₗ[K] D :=
  (R p.1 - LinearMap.id).prod (R p.2 - LinearMap.id)

/-- The pair of path integrals after `n` substitutions. -/
@[expose] public def paths : ℕ → D →ₗ[K] D
  | 0 => LinearMap.id
  | n + 1 =>
    let p := paths n
    let u := (fib (x, y) n).1
    let a := (LinearMap.fst K V V).comp p
    let b := (LinearMap.snd K V V).comp p
    b.prod (a + (R u).comp b)

/-- The two errors in the periodicity relations. -/
@[expose] public def T : D →ₗ[K] D := paths 9 - LinearMap.id

private theorem paths_succ (n : ℕ) (d : D) : paths (n + 1) d =
    ((paths n d).2, (paths n d).1 + R (fib (x, y) n).1 (paths n d).2) := by
  rw [paths]; rfl

/-- Gradients telescope along both relators. -/
public theorem T_grad (f : V) : T (grad (x, y) f) = 0 := by
  have e (n : ℕ) : paths n (grad (x, y) f) = grad (fib (x, y) n) f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [paths_succ, ih, fib]
      refine Prod.ext rfl (funext fun g => ?_)
      let p := fib (x, y) n
      change f (g * p.1) - f g + (f (g * p.1 * p.2) - f (g * p.1)) = f (g * (p.1 * p.2)) - f g
      rw [mul_assoc]
      abel
  exact sub_eq_zero.mpr ((e 9).trans (by rw [periodic]; rfl))

-- A linear map commuting with right steps also commutes with both edge operators.
/-- Naturality of gradients and relator errors under maps commuting with right translations. -/
public theorem natural (l : V →ₗ[K] V) (hl : ∀ u f, l (R u f) = R u (l f)) :
    (∀ f, l.prodMap l (grad (x, y) f) = grad (x, y) (l f)) ∧
    ∀ d, l.prodMap l (T d) = T (l.prodMap l d) := by
  constructor
  · intro f
    exact Prod.ext ((map_sub l _ _).trans (congrArg (· - l f) (hl x f)))
      ((map_sub l _ _).trans (congrArg (· - l f) (hl y f)))
  intro d
  have e (n : ℕ) : l.prodMap l (paths n d) = paths n (l.prodMap l d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [paths_succ, paths_succ, ← ih]
      exact Prod.ext rfl ((map_add l _ _).trans (congrArg (l (paths n d).1 + ·) (hl _ _)))
  exact (map_sub (l.prodMap l) (paths 9 d) d).trans (congrArg (· - l.prodMap l d) (e 9))

private def edge (u : F) (h : V) : Perm (F × K) where
  toFun p := (p.1 * u, p.2 + h p.1)
  invFun p := (p.1 * u⁻¹, p.2 - h (p.1 * u⁻¹))
  left_inv p := by simp
  right_inv p := by simp

private theorem edge_mul (u v : F) (a b : V) :
    (edge u a)⁻¹ * (edge v b)⁻¹ = (edge (u * v) (a + R u b))⁻¹ := by
  rw [← mul_inv_rev]
  congr 1
  apply Perm.ext
  rintro ⟨g, t⟩
  exact Prod.ext (mul_assoc g u v) (add_assoc t (a g) (b (g * u)))

/-- Every labeling with zero relator errors is the gradient of a potential on the group. -/
public theorem integrate (d : D) (hd : T d = 0) : ∃ f, grad (x, y) f = d := by
  let liftPair (p : F × F) (e : D) := ((edge p.1 e.1)⁻¹, (edge p.2 e.2)⁻¹)
  have h (n : ℕ) : fib (liftPair (x, y) d) n = liftPair (fib (x, y) n) (paths n d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [fib, ih, fib, paths_succ]
      exact Prod.ext rfl (edge_mul _ _ _ _)
  have he : paths 9 d = d := sub_eq_zero.mp hd
  have hl := h 9
  rw [periodic, he] at hl
  obtain ⟨φ, hx, hy⟩ := extend _ _ hl
  let p (g : F) := (φ g)⁻¹ (1, 0)
  have first (g : F) : ∀ t : F × K, ((φ g)⁻¹ t).1 = t.1 * g := by
    let S : Subgroup F := {
      carrier := {a | ∀ t : F × K, ((φ a)⁻¹ t).1 = t.1 * a}
      one_mem' := by intro t; rw [map_one, inv_one, mul_one]; rfl
      mul_mem' := by
        intro a b ha hb t
        rw [map_mul, mul_inv_rev, Perm.mul_apply, hb, ha, mul_assoc]
      inv_mem' := by
        intro a ha t
        rw [map_inv, inv_inv, eq_mul_inv_iff_mul_eq]
        exact (ha (φ a t)).symm.trans (congrArg Prod.fst ((φ a).symm_apply_apply t)) }
    apply generate S _ _ g
    · intro t
      rw [hx, inv_inv]; rfl
    · intro t
      rw [hy, inv_inv]; rfl
  have hs (g : F) : (p g).1 = g := (first g (1, 0)).trans (one_mul g)
  refine ⟨fun g => (p g).2, Prod.ext (funext fun g => ?_) (funext fun g => ?_)⟩
  · change (p (g * x)).2 - (p g).2 = d.1 g
    unfold p
    rw [map_mul, mul_inv_rev, Perm.mul_apply, hx, inv_inv]
    change (p g).2 + d.1 (p g).1 - (p g).2 = _
    rw [hs, add_sub_cancel_left]
  · change (p (g * y)).2 - (p g).2 = d.2 g
    unfold p
    rw [map_mul, mul_inv_rev, Perm.mul_apply, hy, inv_inv]
    change (p g).2 + d.2 (p g).1 - (p g).2 = _
    rw [hs, add_sub_cancel_left]

private def area (p : F × F) (d : D) (g : F) : K :=
  d.1 g + d.2 (g * p.1) - d.2 (g * c) - d.1 (g * c * p.2)

private theorem area_step (n : ℕ) (d : D) (g : F) :
    area (fib (x, y) (n + 1)) (paths (n + 1) d) g =
      -area (fib (x, y) n) (paths n d) (g * c) := by
  let p := fib (x, y) n
  let e := paths n d
  have eq : g * c * (p.1 * p.2) = g * p.2 * p.1 := by
    rw [← show c * (p.2 * p.1) = p.1 * p.2 from swap n, ← mul_assoc, mul_assoc g c c,
      cc, mul_one, mul_assoc]
  rw [paths_succ, fib]
  change e.2 g + (e.1 (g * p.2) + e.2 (g * p.2 * p.1)) - (e.1 (g * c) + e.2 (g * c * p.1)) -
    e.2 (g * c * (p.1 * p.2)) = -area p e (g * c)
  rw [eq, area, mul_assoc g c c, cc, mul_one]
  abel

/-- The commutator integral of a relator error is unchanged by right multiplication by `c`. -/
public theorem constraint (d : D) (g : F) :
    let e := T d
    e.1 (g * c) + e.2 (g * c * x) - e.2 g - e.1 (g * y) =
      e.1 g + e.2 (g * x) - e.2 (g * c) - e.1 (g * c * y) := by
  have h (n : ℕ) : area (fib (x, y) n) (paths n d) (g * c) - area (x, y) d (g * c) =
      area (fib (x, y) n) (paths n d) g - area (x, y) d g := by
    induction n with
    | zero => simp [fib, paths]
    | succ n ih =>
      rw [area_step, area_step, mul_assoc g c c, cc, mul_one]
      linear_combination ih
  specialize h 9
  simp only [periodic, area, mul_assoc g c c, cc, mul_one] at h
  simp only [T, LinearMap.sub_apply, LinearMap.id_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  linear_combination h

private theorem vertices {v : ℕ → Q} (h₀ : v 0 = X) (h₁ : v 1 = Y)
    (hv : ∀ n < 9, v (n + 2) = v n * v (n + 1)) (n : ℕ) (hn : n ≤ 9) :
    fib (X, Y) n = (v n, v (n + 1)) := by
  induction n with
  | zero => rw [fib, h₀, h₁]
  | succ n ih => rw [fib, ih (by omega), hv n (by omega)]

private theorem quotient_exists : ∃ φ : F →* Q, φ x = X ∧ φ y = Y := by
  obtain ⟨v, _, h₀, h₁, h₉, h₁₀, hv, _⟩ := certificate
  exact extend X Y (by rw [vertices h₀ h₁ hv 9 le_rfl, h₉, h₁₀])

/-- The quotient map to the product of the cyclic and quaternion groups. -/
public noncomputable def π : F →* Q := quotient_exists.choose

/-- Image of the first generator. -/
public theorem πx : π x = X := quotient_exists.choose_spec.1

/-- Image of the second generator. -/
public theorem πy : π y = Y := quotient_exists.choose_spec.2

/-- The commutator maps to the quaternion involution. -/
public theorem πc : π c = Z := by
  rw [c, map_mul, map_mul, map_mul, map_inv, map_inv, πx, πy]
  decide +kernel

open Multiplicative QuaternionGroup in
/-- The generators reach all 152 elements of the quotient. -/
public theorem onto : Function.Surjective π := by
  have hx : X ∈ π.range := ⟨x, πx⟩
  have hy : Y ∈ π.range := ⟨y, πy⟩
  have hr (r : Multiplicative (ZMod 19)) : (r, (1 : QuaternionGroup 2)) ∈ π.range := by
    have e : (X ^ 20) ^ r.toAdd.val = (r, 1) := by
      change Fin 19 at r
      revert r
      decide +kernel
    rw [← e]
    exact π.range.pow_mem (π.range.pow_mem hx 20) _
  have ha (k : ZMod 4) : ((1 : Multiplicative (ZMod 19)), a k) ∈ π.range := by
    have e : (X ^ 57) ^ k.val = (1, a k) := by
      change Fin 4 at k
      revert k
      decide +kernel
    rw [← e]
    exact π.range.pow_mem (π.range.pow_mem hx 57) _
  rintro ⟨r, k | k⟩
  · exact show (r, a k) ∈ π.range by simpa using π.range.mul_mem (hr r) (ha k)
  · have hj : ((1 : Multiplicative (ZMod 19)), xa 0) ∈ π.range := by
      rw [← show Y ^ 57 = (1, xa 0) by decide +kernel]
      exact π.range.pow_mem hy _
    have e : (1, xa 0) * (1, a k) = ((1, xa k) : Q) := by
      change Fin 4 at k
      revert k
      decide +kernel
    have hk := π.range.mul_mem hj (ha k)
    rw [e] at hk
    exact show (r, xa k) ∈ π.range by simpa using π.range.mul_mem (hr r) hk

/-- The independent second labels from the certificate solve the relators after pullback. -/
public theorem solutions : ∃ b : Fin 18 → Q → K, LinearIndependent K b ∧
    (∀ i q, b i (q * Z) = -b i q) ∧ ∀ i, T (0, b i ∘ π) = 0 := by
  obtain ⟨v, b, h₀, h₁, _, _, hv, hb, he, hi⟩ := certificate
  refine ⟨fun i => b i 1, hi, fun i => (he i).2.2.2, fun i => ?_⟩
  have e (n : ℕ) (hn : n ≤ 9) : paths n (0, b i 1 ∘ π) = (b i n ∘ π, b i (n + 1) ∘ π) := by
    induction n with
    | zero => rw [(he i).1]; rfl
    | succ n ih =>
      rw [paths_succ, ih (by omega)]
      refine Prod.ext rfl (funext fun g => ?_)
      have hp : π (fib (x, y) n).1 = v n := by
        have h := map_fib π (x, y) n
        rw [show Prod.map π π (x, y) = (X, Y) from Prod.ext πx πy,
          vertices h₀ h₁ hv n (by omega)] at h
        exact congrArg Prod.fst h
      change b i n (π g) + b i (n + 1) (π (g * (fib (x, y) n).1)) = b i (n + 2) (π g)
      rw [map_mul, hp, hb i n (by omega)]
  apply sub_eq_zero.mpr
  change paths 9 _ = _
  rw [e 9 le_rfl, (he i).2.1, (he i).2.2.1]
  rfl

open Additive in
private theorem abelian_period {A : Type} [CommGroup A] (a b : A)
    (h : fib (a, b) 9 = (a, b)) : a ^ 76 = 1 ∧ b ^ 76 = 1 := by
  let p := fib (a, b) 9
  let u := ofMul p.1 - ofMul a
  let v := ofMul p.2 - ofMul b
  have hu : u = 0 := sub_eq_zero.mpr (congrArg (fun t => ofMul t.1) h)
  have hv : v = 0 := sub_eq_zero.mpr (congrArg (fun t => ofMul t.2) h)
  have add (s t : A) : ofMul (s * t) = ofMul s + ofMul t := rfl
  have e : (76 : ℕ) • ofMul a = (34 : ℕ) • v - (54 : ℕ) • u ∧
      (76 : ℕ) • ofMul b = (34 : ℕ) • u - (20 : ℕ) • v := by
    simp only [u, v, p, fib, add]
    constructor <;> abel
  rw [hu, hv] at e
  simp only [smul_zero, sub_zero] at e
  exact e

-- In any quotient killing c the two generators commute. The determinant of the two
-- period relations in additive notation is -76.
private theorem powers (S : Subgroup F) [S.Normal] (hc : c ∈ S) (g : F) : g ^ 76 ∈ S := by
  let φ := QuotientGroup.mk' S
  have hxy : Commute (φ x) (φ y) := by
    have h : φ c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
    have hs := congrArg φ (show c * (y * x) = x * y from swap 0)
    rw [map_mul, h, one_mul, map_mul, map_mul] at hs
    exact hs.symm
  have all (u : F) (hx : Commute (φ u) (φ x)) (hy : Commute (φ u) (φ y)) (v : F) :
      Commute (φ u) (φ v) := by
    let H : Subgroup F := {
      carrier := {a | Commute (φ u) (φ a)}
      one_mem' := by rw [Set.mem_ofPred_eq, map_one]; exact Commute.one_right _
      mul_mem' := by
        intro a b ha hb
        rw [Set.mem_ofPred_eq, map_mul]
        exact Commute.mul_right ha hb
      inv_mem' := by
        intro a ha
        rw [Set.mem_ofPred_eq, map_inv]
        exact Commute.inv_right ha }
    exact generate H hx hy v
  let _ : CommGroup (F ⧸ S) := {
    (inferInstance : Group (F ⧸ S)) with
    mul_comm := by
      intro a b
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective S a
      obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective S b
      exact all u (all x (.refl _) hxy u).symm (all y hxy.symm (.refl _) u).symm v }
  have h : fib (φ x, φ y) 9 = (φ x, φ y) := by
    exact (map_fib φ (x, y) 9).symm.trans (by rw [periodic]; rfl)
  obtain ⟨hx, hy⟩ := abelian_period _ _ h
  let H : Subgroup F := {
    carrier := {a | φ a ^ 76 = 1}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      rw [Set.mem_ofPred_eq, map_mul, mul_pow, show φ a ^ 76 = 1 from ha, one_mul]
      exact hb
    inv_mem' := by
      intro a ha
      rw [Set.mem_ofPred_eq, map_inv, inv_pow, show φ a ^ 76 = 1 from ha, inv_one] }
  apply (QuotientGroup.eq_one_iff _).mp
  change φ (g ^ 76) = 1
  rw [map_pow]
  exact generate H hx hy g

/-- The central involution of the quotient commutes with every vertex. -/
public theorem central (q : Q) : q * Z = Z * q := by
  refine Prod.ext (mul_comm _ _) ?_
  change q.2 * Z.2 = Z.2 * q.2
  generalize q.2 = v
  cases v with
  | a k | xa k => change Fin 4 at k; fin_cases k <;> decide +kernel

/-- A potential with constant left differences over the kernel and fixed by `c`
already descends to the quotient. -/
public theorem descend (f : V) (hf : ∀ u, π u = 1 → ∀ g, f (u * g) - f g = f u - f 1)
    (hc : ∀ g, f (c * g) = f g) (u : F) (hu : π u = 1) (g : F) : f (u * g) = f g := by
  let S : Subgroup F := {
    carrier := {a | ∀ t, f (a * t) = f t}
    one_mem' := by simp
    mul_mem' := by intro a b ha hb t; rw [mul_assoc, ha, hb]
    inv_mem' := by intro a ha t; simpa using (ha (a⁻¹ * t)).symm }
  have h : c ∈ S.normalCore := by
    intro a
    let b := a * c * a⁻¹
    have hb : b * b = 1 := by
      dsimp [b]
      rw [mul_assoc, mul_assoc a c a⁻¹, inv_mul_cancel_left, ← mul_assoc, mul_assoc a c c, cc,
        mul_one, mul_inv_cancel]
    have hm : π (c * b) = 1 := by
      simp only [b, map_mul, map_inv, πc, central (π a), mul_inv_cancel_right]
      decide +kernel
    have he (t : F) : f (b * t) - f t = f b - f 1 := by
      simpa only [mul_assoc, hc] using hf _ hm t
    intro t
    have h₁ := he (b * t)
    rw [← mul_assoc, hb, one_mul, ← he t] at h₁
    change f (b * t) = f t
    have ht : (2 : K) * (f (b * t) - f t) = 0 := by linear_combination -h₁
    exact sub_eq_zero.mp ((show ∀ a : K, 2 * a = 0 → a = 0 by decide) _ ht)
  have e : f (u ^ 76 * g) = f g := S.normalCore_le (powers _ h u) g
  have hn (n : ℕ) : f (u ^ n * g) - f g = (n : K) * (f u - f 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul, ← ih, ← hf _ hu (u ^ n * g)]
      abel
  have hz := hn 76
  rw [e, sub_self, show ((76 : ℕ) : K) = 1 by decide, one_mul] at hz
  exact sub_eq_zero.mp ((hf _ hu g).trans hz.symm)

end BurnsPresentation
