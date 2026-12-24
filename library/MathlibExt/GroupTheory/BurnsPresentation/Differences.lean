/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsPresentation.FibonacciCover
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Push

/-!
# Growth from differences on the Fibonacci cover

Filter functions by the number of left differences along the kernel needed to kill them.
Every top difference takes values in the functions on the base. When it is nonzero, right
translations and multiplication by base functions make it onto. This lets us count the
layers by cutting them one difference at a time, without choosing a basis of differences.
-/

namespace BurnsPresentation

open Module Submodule LinearMap

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable section

/-- Left translation of functions. -/
@[expose] public def L (u : F) : V →ₗ[K] V := LinearMap.funLeft K K (u * ·)

/-- Difference along a left translation. -/
@[expose] public def Δ (u : F) : V →ₗ[K] V := L u - LinearMap.id

/-- The `n`th layer consists of the functions killed by all `n`-fold left differences
along the kernel of the quaternion quotient. -/
@[expose] public def E : ℕ → Submodule K V
  | 0 => ⊥
  | n + 1 => ⨅ u, ⨅ _ : π u = 1, (E n).comap (Δ u)

/-- The layer condition expressed in terms of single differences. -/
public theorem mem_E {n : ℕ} {f : V} :
    f ∈ E (n + 1) ↔ ∀ u, π u = 1 → Δ u f ∈ E n := by
  simp only [E, mem_iInf, mem_comap]

/-- Base functions are precisely the functions fixed by kernel translations. -/
public theorem base {f : V} : f ∈ E 1 ↔ ∀ u, π u = 1 → ∀ g, f (u * g) = f g := by
  rw [mem_E]
  simp only [E, mem_bot, Δ, LinearMap.sub_apply, id_apply, sub_eq_zero]
  exact forall_congr' fun _ => forall_congr' fun _ => funext_iff

/-- Base functions have the same value at any two lifts of a vertex. -/
public theorem same {f : V} (hf : f ∈ E 1) {g h : F} (he : π g = π h) : f g = f h := by
  simpa using base.mp hf (g * h⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel]) h

/-- Pullback of a function on the 152 vertices. -/
@[expose] public def pull : (Q → K) →ₗ[K] V := LinearMap.funLeft K K π

/-- Pullback identifies the function space on the quotient with the first layer. -/
public theorem range_pull : LinearMap.range pull = E 1 := by
  ext f
  constructor
  · rintro ⟨b, rfl⟩
    exact base.mpr fun u hu g => congrArg b (by rw [map_mul, hu, one_mul])
  · intro hf
    choose r hr using onto
    exact ⟨fun q => f (r q), funext fun g => same hf (hr (π g))⟩

/-- Pullback along the quotient map is injective by
`LinearMap.funLeft_injective_of_surjective`. -/
public theorem pull_injective : Function.Injective pull :=
  LinearMap.funLeft_injective_of_surjective K K π onto

/-- The first layer has one coordinate per vertex. -/
public theorem dim_base : finrank K (E 1) = 152 := by
  let _ : Fintype (Multiplicative (ZMod 19)) := Fintype.ofEquiv _ Multiplicative.ofAdd
  rw [← range_pull, finrank_range_of_inj pull_injective, finrank_pi, Fintype.card_prod,
    QuaternionGroup.card, Fintype.card_congr Multiplicative.ofAdd.symm, ZMod.card]

/-- Zero gradient means a constant function. -/
public theorem constant {f : V} (h : grad (x, y) f = 0) (g : F) : f g = f 1 := by
  let S : Subgroup F := {
    carrier := {a | ∀ t, f (t * a) = f t}
    one_mem' := by simp
    mul_mem' := by intro a b ha hb t; rw [← mul_assoc, hb, ha]
    inv_mem' := by intro a ha t; simpa using (ha (t * a⁻¹)).symm }
  have hx : x ∈ S := fun t => sub_eq_zero.mp (congrFun (congrArg Prod.fst h) t)
  have hy : y ∈ S := fun t => sub_eq_zero.mp (congrFun (congrArg Prod.snd h) t)
  simpa using show f (1 * g) = f 1 from generate S hx hy g 1

private inductive Symbol : ℕ → (V →ₗ[K] V) → Prop
  | nil : Symbol 0 LinearMap.id
  | cons {n l} (s : Symbol n l) (u : F) (hu : π u = 1) : Symbol (n + 1) (l.comp (Δ u))

private theorem annihilate (n : ℕ) (f : V) : f ∈ E n ↔ ∀ l, Symbol n l → l f = 0 := by
  induction n generalizing f with
  | zero =>
    rw [E, mem_bot]
    exact ⟨fun h l _ => by rw [h, map_zero], fun h => h _ .nil⟩
  | succ n ih =>
    rw [mem_E]
    constructor
    · intro h l s
      cases s with
      | cons t u hu => exact (ih _).mp (h u hu) _ t
    · exact fun h u hu => (ih _).mpr fun l s => h _ (.cons s u hu)

private theorem drop {n l} (s : Symbol n l) (k : ℕ) {f : V} (hf : f ∈ E (k + n)) :
    l f ∈ E k := by
  induction s generalizing f with
  | nil => exact hf
  | cons _ u hu ih => exact ih (mem_E.mp hf u hu)

private theorem right {n l} (s : Symbol n l) (u : F) (f : V) : l (R u f) = R u (l f) := by
  induction s generalizing f with
  | nil => rfl
  | cons _ v _ ih =>
    have eq : Δ v (R u f) = R u (Δ v f) := by
      funext g
      exact congrArg (· - f (g * u)) (congrArg f (mul_assoc v g u))
    rw [comp_apply, eq, ih]; rfl

private theorem mask {n l} (s : Symbol n l) {b : V} (hb : b ∈ E 1) (f : V) :
    l (b * f) = b * l f := by
  induction s generalizing f with
  | nil => rfl
  | cons _ v hv ih =>
    have eq : Δ v (b * f) = b * Δ v f := by
      funext g
      change b (v * g) * f (v * g) - b g * f g = b g * (f (v * g) - f g)
      rw [base.mp hb v hv, mul_sub]
    rw [comp_apply, eq, ih]; rfl

private theorem increasing (n : ℕ) : E n ≤ E (n + 1) := by
  induction n with
  | zero => rw [E]; exact bot_le
  | succ n ih => exact fun _ h => mem_E.mpr fun u hu => ih (mem_E.mp h u hu)

/-- Rank-nullity on a subspace, by `LinearMap.finrank_range_add_finrank_ker` applied to the
restriction of the linear map. -/
public theorem dimensions {A B : Type} [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] (S : Submodule K A) (l : A →ₗ[K] B) :
    finrank K (S.map l) + finrank K (S ⊓ LinearMap.ker l : Submodule K A) = finrank K S := by
  have e := (l.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq, map_comap_subtype] at e
  exact e

private theorem full {n l} (s : Symbol n l) (W : Submodule K V) (hw : W ≤ E (n + 1))
    (hr : ∀ u f, f ∈ W → R u f ∈ W) (hm : ∀ b ∈ E 1, ∀ f ∈ W, b * f ∈ W)
    (f : V) (hf : f ∈ W) (h : l f ≠ 0) : W.map l = E 1 := by
  classical
  let _ : Fintype (Multiplicative (ZMod 19)) := Fintype.ofEquiv _ Multiplicative.ofAdd
  have hb (a : V) (ha : a ∈ W) : l a ∈ E 1 := drop s 1 (by rw [add_comm]; exact hw ha)
  refine le_antisymm (map_le_iff_le_comap.mpr fun a ha => hb a ha) ?_
  intro b hbase
  obtain ⟨g, hg⟩ := Function.ne_iff.mp h
  change l f g ≠ 0 at hg
  let part (q : Q) : V := fun t => if π t = q then b t else 0
  have sum : ∑ q, part q = b := by
    funext t
    simp [Finset.sum_apply, part]
  rw [← sum]
  apply Submodule.sum_mem
  intro q _
  obtain ⟨a, rfl⟩ := onto q
  let m : V := fun t => part (π a) t / l f g
  have hmem : m ∈ E 1 := by
    refine base.mpr fun u hu t => ?_
    simp [m, part, map_mul, hu, base.mp hbase _ hu]
  refine ⟨_, hm m hmem _ (hr (a⁻¹ * g) f hf), ?_⟩
  rw [mask s hmem, right s]
  funext t
  change part (π a) t / l f g * l f (t * (a⁻¹ * g)) = part (π a) t
  by_cases ht : π t = π a
  · rw [same (hb f hf) (show π (t * (a⁻¹ * g)) = π g by simp [map_mul, ht]),
      div_mul_cancel₀ _ hg]
  · simp [part, ht]

variable (hF : Finite F)
include hF

-- Cut by a nonzero top difference and repeat. Each cut has codimension exactly 152,
-- even after imposing the previous cuts, because they respect translations and masks.
private theorem cuts (n : ℕ) (P : Submodule K V → Prop) (start : P (E n))
    (step : ∀ W : Submodule K V, W ≤ E (n + 1) → ∀ l, Symbol n l →
      finrank K W = finrank K (W ⊓ LinearMap.ker l : Submodule K V) + 152 →
      P (W ⊓ LinearMap.ker l) → P W) : P (E (n + 1)) := by
  suffices aux : ∀ k, ∀ W : Submodule K V, finrank K W ≤ k → E n ≤ W → W ≤ E (n + 1) →
      (∀ u f, f ∈ W → R u f ∈ W) → (∀ b ∈ E 1, ∀ f ∈ W, b * f ∈ W) → P W by
    refine aux _ _ le_rfl (increasing _) le_rfl ?_ ?_
    · intro u f hf
      exact (annihilate _ _).mpr fun l s => by rw [right s, (annihilate _ _).mp hf _ s, map_zero]
    · intro b hb f hf
      exact (annihilate _ _).mpr fun l s => by rw [mask s hb, (annihilate _ _).mp hf _ s, mul_zero]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hk hw hW hr hm
    by_cases he : W ≤ E n
    · rwa [le_antisymm he hw]
    obtain ⟨f, hf, hne⟩ := Set.not_subset.mp he
    change f ∉ E n at hne
    rw [annihilate] at hne
    push Not at hne
    obtain ⟨l, s, hl⟩ := hne
    have hd := dimensions W l
    rw [full s W hW hr hm f hf hl, dim_base] at hd
    apply step W hW l s (by omega)
    refine ih _ ?_ _ le_rfl ?_ (inf_le_left.trans hW) ?_ ?_
    · omega
    · exact le_inf hw fun a ha => (annihilate _ _).mp ha _ s
    · intro u a ha
      exact ⟨hr u a ha.1, mem_ker.mpr (by rw [right s, mem_ker.mp ha.2, map_zero])⟩
    · intro b hb a ha
      exact ⟨hm b hb a ha.1, mem_ker.mpr (by rw [mask s hb, mem_ker.mp ha.2, mul_zero])⟩

local notation "P₂ " W:max => Submodule.prod W W

private theorem layer (n b : ℕ) (S : Submodule K D)
    (h : ∀ l, Symbol n l → finrank K ((S ⊓ P₂ (E (n + 1)) : Submodule K D).map (l.prodMap l)) ≤ b) :
    152 * finrank K (S ⊓ P₂ (E (n + 1)) : Submodule K D) + b * finrank K (E n) ≤
      152 * finrank K (S ⊓ P₂ (E n) : Submodule K D) + b * finrank K (E (n + 1)) := by
  refine cuts hF n (fun W => 152 * finrank K (S ⊓ P₂ W : Submodule K D) + b * finrank K (E n) ≤
    152 * finrank K (S ⊓ P₂ (E n) : Submodule K D) + b * finrank K W) le_rfl ?_
  intro W hw l s hd ih
  have he := dimensions (S ⊓ P₂ W) (l.prodMap l)
  have hs := (finrank_mono (map_mono (inf_le_inf_left S (prod_mono hw hw))
    (f := l.prodMap l))).trans (h l s)
  have eq : (S ⊓ P₂ W) ⊓ LinearMap.ker (l.prodMap l) = S ⊓ P₂ (W ⊓ LinearMap.ker l) := by
    rw [ker_prodMap, inf_assoc]
    ext d
    exact and_congr_right' (and_and_and_comm)
  rw [eq] at he
  rw [hd, mul_add]
  omega

local notation "δ" => grad (x, y)

omit hF in
/-- The kernel of the gradient is one-dimensional. -/
public theorem dim_constants : finrank K (LinearMap.ker (grad (x, y))) = 1 := by
  let m : K →ₗ[K] V := {
    toFun := fun a _ => a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective m := fun _ _ h => congrFun h 1
  have he : LinearMap.ker δ = LinearMap.range m := by
    ext f
    constructor
    · exact fun h => ⟨f 1, funext fun g => (constant (mem_ker.mp h) g).symm⟩
    · rintro ⟨a, rfl⟩
      exact mem_ker.mpr (Prod.ext (funext fun _ => sub_self a) (funext fun _ => sub_self a))
  rw [he, finrank_range_of_inj hi, Module.finrank_self]

-- The top differences of a potential whose gradient is in layer n must be constant.
private theorem small_kernel (n : ℕ) :
    152 * finrank K (P₂ (E n) ⊓ LinearMap.ker T : Submodule K D) + 152 ≤
      finrank K (E (n + 1)) + 151 * finrank K (E n) := by
  let A := (P₂ (E n)).comap δ
  have ha (l) (s : Symbol n l) : A.map l ≤ LinearMap.ker δ := by
    rintro _ ⟨f, hf, rfl⟩
    rw [mem_ker, ← (natural l (right s)).1]
    change δ f ∈ P₂ (E n) at hf
    exact Prod.ext ((annihilate _ _).mp hf.1 _ s) ((annihilate _ _).mp hf.2 _ s)
  have he : A ≤ E (n + 1) := by
    change ∀ ⦃f⦄, grad (x, y) f ∈ P₂ (E n) → f ∈ E (n + 1)
    clear ha A
    induction n with
    | zero =>
      intro f hf
      have h : δ f = 0 := Prod.ext hf.1 hf.2
      exact base.mpr fun _ _ g => (constant h _).trans (constant h g).symm
    | succ n ih =>
      intro f hf
      refine mem_E.mpr fun u hu => ih ?_
      have e : Symbol 1 (Δ u) := by
        simpa only [LinearMap.id_comp] using Symbol.cons .nil u hu
      rw [← (natural _ (right e)).1]
      exact ⟨mem_E.mp hf.1 u hu, mem_E.mp hf.2 u hu⟩
  have hd : 152 * finrank K (A ⊓ E (n + 1) : Submodule K V) ≤
      finrank K (E (n + 1)) + 151 * finrank K (E n) := by
    refine cuts hF n (fun W => 152 * finrank K (A ⊓ W : Submodule K V) ≤
      finrank K W + 151 * finrank K (E n)) ?_ ?_
    · have h := finrank_mono (inf_le_right : A ⊓ E n ≤ E n)
      omega
    intro W _ l s h ih
    have e := dimensions (A ⊓ W) l
    rw [inf_assoc] at e
    have t := finrank_mono ((map_mono inf_le_left).trans (ha l s) : (A ⊓ W).map l ≤ _)
    rw [dim_constants] at t
    omega
  rw [inf_eq_left.mpr he] at hd
  have hk : LinearMap.ker δ ≤ A := by
    intro f hf
    exact mem_comap.mpr ((mem_ker.mp hf).symm ▸ (P₂ (E n)).zero_mem)
  have hdim := dimensions A δ
  rw [inf_eq_right.mpr hk, dim_constants] at hdim
  have hle : (P₂ (E n) ⊓ LinearMap.ker T : Submodule K D) ≤ A.map δ := by
    rintro d ⟨hd, ht⟩
    obtain ⟨f, rfl⟩ := integrate d (mem_ker.mp ht)
    exact ⟨f, hd, rfl⟩
  have bound := finrank_mono hle
  omega

local notation "Iₜ " n:max => Submodule.map T (P₂ (E n))

private theorem tier (n m b : ℕ)
    (bound : finrank K (Iₜ m ⊓ P₂ (E 1) : Submodule K D) ≤ b) :
    152 * finrank K (Iₜ (m + n) ⊓ P₂ (E (n + 1)) : Submodule K D) + b * finrank K (E n) ≤
      152 * finrank K (Iₜ (m + n) ⊓ P₂ (E n) : Submodule K D) + b * finrank K (E (n + 1)) := by
  apply layer hF
  intro l s
  apply le_trans _ bound
  apply finrank_mono
  rintro _ ⟨d, ⟨⟨e, he, rfl⟩, hd⟩, rfl⟩
  rw [add_comm n 1] at hd
  exact ⟨⟨l.prodMap l e, ⟨drop s m he.1, drop s m he.2⟩, ((natural l (right s)).2 e).symm⟩,
    ⟨drop s 1 hd.1, drop s 1 hd.2⟩⟩

private theorem lower (n m : ℕ)
    (bound : finrank K (LinearMap.range T ⊓ P₂ (E 1) : Submodule K D) ≤ 228) :
    152 * finrank K (Iₜ m ⊓ P₂ (E n) : Submodule K D) ≤ 228 * finrank K (E n) := by
  induction n with
  | zero =>
    have hz : P₂ (E 0) = ⊥ := by ext a; simp [E, Prod.ext_iff]
    rw [hz, inf_bot_eq, Submodule.finrank_eq_zero.mpr rfl, Submodule.finrank_eq_zero.mpr
      (show E 0 = ⊥ from rfl)]
  | succ n ih =>
    have h := layer hF n 228 (Iₜ m) (by
      intro l s
      apply le_trans _ bound
      apply finrank_mono
      rintro _ ⟨d, ⟨⟨e, _, rfl⟩, hd⟩, rfl⟩
      rw [add_comm n 1] at hd
      exact ⟨⟨l.prodMap l e, ((natural l (right s)).2 e).symm⟩, ⟨drop s 1 hd.1, drop s 1 hd.2⟩⟩)
    omega

omit hF in
private theorem image_le (n : ℕ) : Iₜ n ≤ P₂ (E n) := by
  rintro _ ⟨d, hd, rfl⟩
  have h (l) (s : Symbol n l) : l.prodMap l (T d) = 0 := by
    rw [(natural _ (right s)).2]
    have he : l.prodMap l d = 0 :=
      Prod.ext ((annihilate _ _).mp hd.1 _ s) ((annihilate _ _).mp hd.2 _ s)
    rw [he, map_zero]
  exact ⟨(annihilate _ _).mpr fun l s => congrArg Prod.fst (h l s),
    (annihilate _ _).mpr fun l s => congrArg Prod.snd (h l s)⟩

/-- Three bounds for the errors on the base, according to how far up the filtration the
labels are taken, force unbounded dimension growth on a hypothetical finite cover. -/
public theorem growth
    (top : finrank K (Iₜ 1) ≤ 135)
    (second : finrank K (Iₜ 2 ⊓ P₂ (E 1) : Submodule K D) ≤ 210)
    (rest : finrank K (LinearMap.range T ⊓ P₂ (E 1) : Submodule K D) ≤ 228) : False := by
  let a (n : ℕ) := finrank K (E n)
  have a₀ : a 0 = 0 := Submodule.finrank_eq_zero.mpr (show E 0 = ⊥ from rfl)
  have a₁ : a 1 = 152 := dim_base
  have recu (n : ℕ) : 152 + 18 * a n ≤ a (n + 1) + 75 * a (n - 1) + 18 * a (n - 2) := by
    have hk := small_kernel hF n
    have hd := dimensions (P₂ (E n)) T
    rw [((E n).prodEquiv (E n)).finrank_eq, finrank_prod, ← two_mul] at hd
    have hr : 152 * finrank K (Iₜ n) ≤ 135 * a n + 75 * a (n - 1) + 18 * a (n - 2) := by
      match n with
      | 0 => dsimp only [a] at a₀; omega
      | 1 => omega
      | k + 2 =>
        have h₁ := tier hF (k + 1) 1 135 ((finrank_mono inf_le_left).trans top)
        have h₂ := tier hF k 2 210 second
        have h₃ := lower hF k (k + 2) rest
        rw [add_comm 1 (k + 1), inf_eq_left.mpr (image_le _)] at h₁
        rw [add_comm 2 k] at h₂
        rw [show k + 1 + 1 = k + 2 by rfl] at h₁
        rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
        dsimp only [a]
        omega
    have combine (r s t u v w : ℕ) (h : r + s = 2 * t)
        (h' : 152 * s + 152 ≤ u + 151 * t) (h'' : 152 * r ≤ 135 * t + 75 * v + 18 * w) :
        152 + 18 * t ≤ u + 75 * v + 18 * w := by omega
    exact combine _ _ _ _ _ _ hd hk hr
  have factor (n : ℕ) : 9 * a n < a (n + 1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h := recu n
      match n with
      | 0 => change 9 * a 0 < a 1; omega
      | 1 =>
        change 152 + 18 * a 1 ≤ a (1 + 1) + 75 * a 0 + 18 * a 0 at h
        omega
      | k + 2 =>
        have h₁ := ih (k + 1) (by omega)
        have h₂ := ih k (by omega)
        rw [show k + 1 + 1 = k + 2 by rfl] at h₁
        rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel] at h
        omega
  have large (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := factor n; omega
  let m := finrank K V
  exact (Nat.not_succ_le_self m) ((large (m + 1)).trans (E _).finrank_le)

end

end BurnsPresentation
