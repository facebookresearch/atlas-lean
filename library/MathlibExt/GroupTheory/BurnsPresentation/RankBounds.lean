/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsPresentation.Differences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The three rank bounds for the Fibonacci presentation

On the quotient the independent odd solutions supplement the gradients. One layer higher,
the odd part of every error that descends is already the error of a base labeling. In the
remaining layers, the commutator constraint still rules out an entire odd coordinate.
-/

namespace BurnsPresentation

open Module LinearMap Submodule

noncomputable section

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "B" => E 1
local notation "δ" => grad (x, y)
local notation "P₂ " W:max => Submodule.prod W W

private def plus : Submodule K V := B ⊓ LinearMap.ker (Δ c)
private def minus : Submodule K V := B ⊓ LinearMap.ker (L c + LinearMap.id)

private theorem odd_iff {f : V} : f ∈ minus ↔ f ∈ B ∧ ∀ g, f (c * g) = -f g := by
  rw [minus, Submodule.mem_inf]
  refine and_congr_right' ?_
  rw [mem_ker, LinearMap.add_apply, id_apply, add_eq_zero_iff_eq_neg, funext_iff]
  rfl

private theorem translate {f : V} (hf : f ∈ B) (u : F) : L u f ∈ B := by
  refine base.mpr fun v hv g => same hf ?_
  simp [map_mul, hv]

private theorem push_c {f : V} (hf : f ∈ B) (g : F) : f (g * c) = f (c * g) :=
  same hf (by rw [map_mul, map_mul, πc, central])

private theorem anti {f : V} (hf : f ∈ B) : Δ c f ∈ minus := by
  refine odd_iff.mpr ⟨(E 1).sub_mem (translate hf c) hf, fun g => ?_⟩
  change f (c * (c * g)) - f (c * g) = -(f (c * g) - f g)
  rw [← mul_assoc, cc, one_mul, neg_sub]

private theorem odd_zero {f : V} (hf : f ∈ minus) (he : ∀ g, f (c * g) = f g) : f = 0 := by
  funext g
  exact (show ∀ a : K, a = -a → a = 0 by decide) _ ((he g).symm.trans ((odd_iff.mp hf).2 g))

private theorem grad_mem {f : V} (hf : f ∈ B) : δ f ∈ P₂ B := by
  have h (u) : R u f ∈ B := base.mpr fun v hv g => same hf (by simp [map_mul, hv])
  exact ⟨(E 1).sub_mem (h x) hf, (E 1).sub_mem (h y) hf⟩

private theorem grad_odd {f : V} (hf : f ∈ minus) : δ f ∈ P₂ minus := by
  have h (u g : F) : f (c * g * u) - f (c * g) = -(f (g * u) - f g) := by
    rw [mul_assoc, (odd_iff.mp hf).2, (odd_iff.mp hf).2, neg_sub_neg, neg_sub]
  exact ⟨odd_iff.mpr ⟨(grad_mem hf.1).1, h x⟩, odd_iff.mpr ⟨(grad_mem hf.1).2, h y⟩⟩

-- Choose one point over each pair of vertices interchanged by the involution.
private abbrev Half := ZMod 19 × Fin 4

open QuaternionGroup in
private def point (i : Half) : Q :=
  (Multiplicative.ofAdd i.1, if i.2 < 2 then a ↑i.2.val else xa ↑(i.2.val - 2))

private theorem covers (q : Q) : ∃ i, π (onto (point i)).choose = q ∨ Z * point i = q := by
  have h (v : QuaternionGroup 2) : ∃ j : Fin 4, (point (0, j)).2 = v ∨
      Z.2 * (point (0, j)).2 = v := by
    cases v with
    | a k | xa k => change Fin 4 at k; fin_cases k <;> decide +kernel
  obtain ⟨r, v⟩ := q
  obtain ⟨j, hj | hj⟩ := h v
  · exact ⟨(r.toAdd, j), Or.inl ((onto _).choose_spec.trans (Prod.ext rfl hj))⟩
  · exact ⟨(r.toAdd, j), Or.inr (Prod.ext (one_mul r) hj)⟩

private theorem half_bound (W : Submodule K V) (hw : W ≤ B) (t : K)
    (ht : ∀ f ∈ W, ∀ g, f (c * g) = t * f g) : finrank K W ≤ 76 := by
  let ev : V →ₗ[K] (Half → K) := LinearMap.funLeft K K (fun i => (onto (point i)).choose)
  have he : Function.Injective (ev.domRestrict W) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨f, hf⟩ h
    apply Subtype.ext
    funext g
    have hz (i : Half) : f (onto (point i)).choose = 0 := congrFun h i
    obtain ⟨i, hi | hi⟩ := covers (π g)
    · exact (same (hw hf) hi.symm).trans (hz i)
    · have he : π (c * (onto (point i)).choose) = π g := by
        rw [map_mul, πc, (onto _).choose_spec, hi]
      exact (same (hw hf) he.symm).trans ((ht _ hf _).trans (by rw [hz, mul_zero]; rfl))
  have e := LinearMap.finrank_le_finrank_of_injective he
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fin, ZMod.card] at e
  exact e

variable (hF : Finite F)
include hF

private theorem dim_sign : finrank K minus = 76 ∧ finrank K plus ≤ 76 := by
  have hm := half_bound minus inf_le_left (-1) (fun f hf g => by
    rw [neg_one_mul]; exact (odd_iff.mp hf).2 g)
  have hp := half_bound plus inf_le_left 1 (fun f hf g => by
    rw [one_mul]; exact sub_eq_zero.mp (congrFun (mem_ker.mp hf.2) g))
  have e := dimensions B (Δ c)
  rw [dim_base] at e
  have ha : (E 1).map (Δ c) ≤ minus := by rintro _ ⟨f, hf, rfl⟩; exact anti hf
  have h := finrank_mono ha
  unfold plus at *
  omega

omit hF in
private theorem period38 {u : F} (hu : π u ^ 38 = Z) {f : V} (hf : f ∈ B)
    (h : ∀ g, f (g * u * u) = f g) (g : F) : f (c * g) = f g := by
  have e (n : ℕ) : f (g * u ^ (2 * n)) = f g := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, sq, ← mul_assoc, ← mul_assoc, h, ih]
  rw [← push_c hf]
  exact (same hf (show π (g * c) = π (g * u ^ (2 * 19)) by
    rw [map_mul, map_mul, πc, map_pow, ← hu])).trans (e 19)

-- A gradient with vanishing first slot has even potential, so its second slot cannot
-- be a nonzero odd labeling.
omit hF in
private theorem separate {f a : V} (hf : f ∈ B) (ha : a ∈ minus) (he : δ f = (0, a)) :
    (0, a) = (0 : D) := by
  have hx (t : F) : f (t * x) = f t := sub_eq_zero.mp (congrFun (congrArg Prod.fst he) t)
  have hy (t : F) : f (t * y) - f t = a t := congrFun (congrArg Prod.snd he) t
  have hc := period38 (u := x) (by rw [πx]; decide +kernel) hf (fun t => by rw [hx, hx])
  refine Prod.ext rfl (odd_zero ha fun g => ?_)
  change a (c * g) = a g
  rw [← hy, ← hy, mul_assoc, hc, hc]

private theorem rank_loss (W : Submodule K V) (hw : W ≤ B) (ho : minus ≤ W)
    (hg : ∀ f ∈ W, δ f ∈ P₂ W) :
    finrank K ((P₂ W).map T) + 18 ≤
      finrank K W + finrank K (W ⊓ LinearMap.ker δ : Submodule K V) := by
  obtain ⟨b, hi, hb, ht⟩ := solutions
  let j : (Q → K) →ₗ[K] D := (LinearMap.inr K V V).comp pull
  have hj : Function.Injective j := fun _ _ h => pull_injective (congrArg Prod.snd h)
  let A := span K (Set.range (j ∘ b))
  have da : finrank K A = 18 := by
    rw [show A = _ from rfl, finrank_span_eq_card (hi.map' j (ker_eq_bot.mpr hj))]
    rfl
  have ha : A ≤ (P₂ W ⊓ LinearMap.ker T : Submodule K D) ⊓ (⊥ : Submodule K V).prod minus := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    have he : pull (b i) ∈ minus := by
      apply odd_iff.mpr
      refine ⟨by rw [← range_pull]; exact ⟨_, rfl⟩, fun g => ?_⟩
      change b i (π (c * g)) = -b i (π g)
      rw [map_mul, πc, ← central, hb]
    exact ⟨⟨⟨W.zero_mem, ho he⟩, mem_ker.mpr (ht i)⟩, ⟨Submodule.zero_mem _, he⟩⟩
  have hs : W.map δ ⊔ A ≤ (P₂ W ⊓ LinearMap.ker T : Submodule K D) := by
    refine sup_le ?_ (ha.trans inf_le_left)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hg f hf, mem_ker.mpr (T_grad f)⟩
  have hd : Disjoint (W.map δ) A := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨f, hf, rfl⟩ h
    have hz : (δ f).1 = 0 := (ha h).2.1
    have he : δ f = (0, (δ f).2) := Prod.ext hz rfl
    exact he.trans (separate (hw hf) (ha h).2.2 he)
  have e := finrank_sup_add_finrank_inf_eq (W.map δ) A
  rw [hd.eq_bot, Submodule.finrank_eq_zero.mpr rfl, da] at e
  have h₁ := finrank_mono hs
  have h₂ := dimensions W δ
  have h₃ := dimensions (P₂ W) T
  rw [(W.prodEquiv W).finrank_eq, finrank_prod, ← two_mul] at h₃
  have calcRank (r s u v w a : ℕ) (e₁ : u + 0 = v + 18) (e₂ : u ≤ s)
      (e₃ : v + a = w) (e₄ : r + s = 2 * w) : r + 18 ≤ w + a := by omega
  exact calcRank _ _ _ _ _ _ e h₁ h₂ h₃

private theorem top_rank : finrank K ((P₂ B).map T) ≤ 135 := by
  have h := rank_loss hF B le_rfl inf_le_left (fun _ => grad_mem)
  have e := finrank_mono (inf_le_right : B ⊓ LinearMap.ker δ ≤ LinearMap.ker δ)
  rw [dim_constants] at e
  rw [dim_base] at h
  omega

private theorem odd_rank : finrank K ((P₂ minus).map T) ≤ 58 := by
  have h := rank_loss hF minus inf_le_left le_rfl (fun _ => grad_odd)
  have he : minus ⊓ LinearMap.ker δ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro f ⟨hf, hg⟩
    exact odd_zero hf fun g => (constant (mem_ker.mp hg) _).trans (constant (mem_ker.mp hg) g).symm
  rw [he, Submodule.finrank_eq_zero.mpr rfl, (dim_sign hF).1] at h
  omega

omit hF in
private theorem constraint_zero {a : V} (ha : a ∈ minus) (hr : (a, (0 : V)) ∈ LinearMap.range T) :
    a = 0 := by
  obtain ⟨d, hd⟩ := hr
  have odd := (odd_iff.mp ha).2
  have h (g : F) : a (g * y) = -a g := by
    have e := constraint d g
    rw [hd] at e
    simp only [Pi.zero_apply, add_zero, sub_zero, push_c ha.1, mul_assoc, odd] at e
    have eq : a (g * c * y) = -a (g * y) := by
      rw [← odd]
      exact same ha.1 (by rw [map_mul, map_mul, map_mul, map_mul, πc, central, mul_assoc])
    have h' : a (g * (c * y)) = -a (g * y) := by rw [← mul_assoc, eq]
    rw [h'] at e
    exact (show ∀ x y : K, -x - y = x - -y → y = -x by decide) _ _ e
  apply odd_zero ha
  exact period38 (u := y) (by rw [πy]; decide +kernel) ha.1 fun g => by rw [h, h, neg_neg]

private theorem rest_rank : finrank K (LinearMap.range T ⊓ P₂ B : Submodule K D) ≤ 228 := by
  let W := LinearMap.range T ⊓ P₂ B
  let j := LinearMap.inl K V V
  have he : Disjoint W (minus.map j) := by
    apply Submodule.disjoint_def.mpr
    rintro _ h ⟨a, ha, rfl⟩
    exact Prod.ext (constraint_zero ha h.1) rfl
  have hs : W ⊔ minus.map j ≤ P₂ B := by
    refine sup_le inf_le_right ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨ha.1, (E 1).zero_mem⟩
  have hi : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have hj : LinearMap.ker j = ⊥ := ker_eq_bot.mpr hi
  have hm := dimensions minus j
  rw [hj, inf_bot_eq, Submodule.finrank_eq_zero.mpr rfl, (dim_sign hF).1] at hm
  have h := finrank_sup_add_finrank_inf_eq W (minus.map j)
  rw [he.eq_bot, Submodule.finrank_eq_zero.mpr rfl] at h
  have hb := finrank_mono hs
  rw [((E 1).prodEquiv B).finrank_eq, finrank_prod, dim_base] at hb
  rw [add_zero] at hm
  rw [hm] at h
  change finrank K W ≤ 228
  omega

omit hF

private theorem delta_natural (u : F) :
    (∀ f, (Δ u).prodMap (Δ u) (δ f) = δ (Δ u f)) ∧
    ∀ d, (Δ u).prodMap (Δ u) (T d) = T ((Δ u).prodMap (Δ u) d) := by
  apply natural
  intro v f
  funext g
  exact congrArg (· - f (g * v)) (congrArg f (mul_assoc u g v))

private theorem zero_base {f : V} (hf : f ∈ B) {u : F} (hu : π u = 1) : Δ u f = 0 :=
  funext fun g => sub_eq_zero.mpr (base.mp hf u hu g)

private theorem fixed {f : V} (hf : δ f ∈ P₂ B) (u : F) (hu : π u = 1) (g : F) :
    f (u * g) - f g = f u - f 1 := by
  have h : δ (Δ u f) = 0 := by
    rw [← (delta_natural u).1]
    exact Prod.ext (zero_base hf.1 hu) (zero_base hf.2 hu)
  exact (constant h g).trans (congrArg (fun t => f t - f 1) (mul_one u))

private theorem normalized (f : V) : δ (f - fun _ => f 1) = δ f := by
  rw [map_sub, show δ (fun _ => f 1) = 0 from
    Prod.ext (funext fun _ => sub_self _) (funext fun _ => sub_self _), sub_zero]

private theorem even_potential (d : D) (hd : d ∈ P₂ plus) (h : T d = 0) :
    ∃ f ∈ B, f 1 = 0 ∧ δ f = d := by
  obtain ⟨f, rfl⟩ := integrate d h
  have hc : δ (Δ c f) = 0 := by
    rw [← (delta_natural c).1]
    exact Prod.ext (mem_ker.mp hd.1.2) (mem_ker.mp hd.2.2)
  have he (g : F) : f (c * g) = f g := by
    have e : f (c * (c * g)) - f (c * g) = f (c * g) - f g :=
      (constant hc (c * g)).trans (constant hc g).symm
    rw [← mul_assoc, cc, one_mul] at e
    exact (show ∀ a b : K, b - a = a - b → a = b by decide) _ _ e
  have hf : f ∈ B := base.mpr (descend f (fixed ⟨hd.1.1, hd.2.1⟩) he)
  refine ⟨f - fun _ => f 1, (E 1).sub_mem hf ?_, sub_self _, normalized f⟩
  exact base.mpr fun _ _ _ => rfl

/-- The kernel coordinate after a choice of representatives. -/
private def coord (g : F) := g * (onto (π g)).choose⁻¹

private theorem coord_mem (g : F) : π (coord g) = 1 := by
  rw [coord, map_mul, map_inv, (onto _).choose_spec, mul_inv_cancel]

private theorem coord_mul {u : F} (hu : π u = 1) (g : F) : coord (u * g) = u * coord g := by
  simp only [coord, map_mul, hu, one_mul, mul_assoc]

private theorem conjugate {u : F} (hu : π u = 1) : π (c * u * c) = 1 := by
  rw [map_mul, map_mul, hu, mul_one, ← map_mul, cc, map_one]

-- A kernel character α has α(cuc) = -α(u). Extend it over each right coset and
-- apply descent to the sum of the extension and its translate.
private theorem sign (a : F → K) (ha : ∀ u, π u = 1 → ∀ v, π v = 1 → a (u * v) = a u + a v)
    (u : F) (hu : π u = 1) : a (c * u * c) = -a u := by
  let f : V := fun g => a (coord g) + a (coord (c * g))
  have e (v : F) (hv : π v = 1) (g : F) : f (v * g) - f g = a v + a (c * v * c) := by
    have h : c * (v * g) = c * v * c * (c * g) := by
      rw [mul_assoc (c * v) c, ← mul_assoc c c, cc, one_mul, mul_assoc]
    dsimp only [f]
    rw [h, coord_mul hv, coord_mul (conjugate hv), ha v hv _ (coord_mem _),
      ha _ (conjugate hv) _ (coord_mem _)]
    ring
  have hf (v : F) (hv : π v = 1) (g : F) : f (v * g) - f g = f v - f 1 := by
    rw [e _ hv, ← e _ hv 1, mul_one]
  have hc (g : F) : f (c * g) = f g := by
    dsimp only [f]
    rw [← mul_assoc, cc, one_mul, add_comm]
  have h := e u hu 1
  rw [descend f hf hc u hu, sub_self, eq_comm, add_comm] at h
  exact add_eq_zero_iff_eq_neg.mp h

private theorem delta_add {f : V} (hf : f ∈ E 2) {u v : F} (hu : π u = 1) (hv : π v = 1) :
    Δ (u * v) f = Δ u f + Δ v f := by
  funext g
  have e := base.mp (mem_E.mp hf u hu) v hv g
  change f (u * (v * g)) - f (v * g) = f (u * g) - f g at e
  change f (u * v * g) - f g = f (u * g) - f g + (f (v * g) - f g)
  rw [mul_assoc, ← e, sub_add_sub_cancel]

private theorem even_diff {f : V} (hf : f ∈ E 2) {u : F} (hu : π u = 1) :
    Δ u (Δ c f) ∈ plus := by
  have hs (g : F) : Δ (c * u * c) f g = -Δ u f g :=
    sign (fun v => Δ v f g) (fun _ hv _ hw => congrFun (delta_add hf hv hw) g) u hu
  have he : Δ u (Δ c f) = -(L c (Δ u f) + Δ u f) := by
    funext g
    have h := hs (c * g)
    change f (c * u * c * (c * g)) - f (c * g) = -(f (u * (c * g)) - f (c * g)) at h
    rw [mul_assoc (c * u) c, ← mul_assoc c c, cc, one_mul, mul_assoc] at h
    change f (c * (u * g)) - f (u * g) - (f (c * g) - f g) =
      -(f (u * (c * g)) - f (c * g) + (f (u * g) - f g))
    linear_combination h
  rw [he]
  have hb := mem_E.mp hf u hu
  refine ⟨(E 1).neg_mem ((E 1).add_mem (translate hb c) hb), mem_ker.mpr ?_⟩
  funext g
  change -(Δ u f (c * (c * g)) + Δ u f (c * g)) - -(Δ u f (c * g) + Δ u f g) = 0
  rw [← mul_assoc, cc, one_mul, add_comm, sub_self]

local notation "∂ " u:max => LinearMap.prodMap (Δ u) (Δ u)

private theorem lift_potentials {e : D} (he : ∀ u, π u = 1 → (∂ u) e ∈ P₂ plus)
    (ht : T e ∈ P₂ B) : ∃ f, e - δ f ∈ P₂ B := by
  have hp (u : F) : ∃ p : V, π u = 1 → p ∈ B ∧ p 1 = 0 ∧ δ p = (∂ u) e := by
    by_cases hu : π u = 1
    · have h : T ((∂ u) e) = 0 := by
        rw [← (delta_natural u).2]
        exact Prod.ext (zero_base ht.1 hu) (zero_base ht.2 hu)
      obtain ⟨p, h₁, h₂⟩ := even_potential _ (he u hu) h
      exact ⟨p, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose p hp using hp
  have he₂ : e ∈ P₂ (E 2) :=
    ⟨mem_E.mpr fun u hu => (he u hu).1.1, mem_E.mpr fun u hu => (he u hu).2.1⟩
  have add (u v : F) (hu : π u = 1) (hv : π v = 1) : p (u * v) = p u + p v := by
    have huv : π (u * v) = 1 := by rw [map_mul, hu, hv, mul_one]
    have h : δ (p (u * v) - (p u + p v)) = 0 := by
      rw [map_sub, map_add, (hp _ huv).2.2, (hp _ hu).2.2, (hp _ hv).2.2]
      exact sub_eq_zero.mpr (Prod.ext (delta_add he₂.1 hu hv) (delta_add he₂.2 hu hv))
    apply sub_eq_zero.mp
    funext g
    rw [constant h g, Pi.sub_apply, Pi.add_apply, (hp _ huv).2.1, (hp _ hu).2.1, (hp _ hv).2.1]
    simp
  let f : V := fun g => p (coord g) g
  have df (u : F) (hu : π u = 1) : Δ u f = p u := by
    funext g
    change p (coord (u * g)) (u * g) - p (coord g) g = p u g
    rw [coord_mul hu, add _ _ hu (coord_mem _), Pi.add_apply, base.mp (hp u hu).1 _ hu,
      base.mp (hp _ (coord_mem g)).1 _ hu, add_sub_cancel_right]
  have fixed' (u : F) (hu : π u = 1) : (∂ u) (e - δ f) = 0 := by
    rw [map_sub, (delta_natural u).1, df u hu, (hp _ hu).2.2, sub_self]
  exact ⟨f, mem_E.mpr fun u hu => congrArg Prod.fst (fixed' u hu),
    mem_E.mpr fun u hu => congrArg Prod.snd (fixed' u hu)⟩

private theorem second_image (d : D) (hd : d ∈ P₂ (E 2)) (ht : T d ∈ P₂ B) :
    (∂ c) (T d) ∈ (P₂ minus).map T := by
  have te : T ((∂ c) d) ∈ P₂ B := by
    rw [← (delta_natural c).2]
    exact ⟨(anti ht.1).1, (anti ht.2).1⟩
  obtain ⟨f, hf⟩ := lift_potentials (e := (∂ c) d)
    (fun _ hu => ⟨even_diff hd.1 hu, even_diff hd.2 hu⟩) te
  -- Twice the square of the difference is the difference itself in characteristic five.
  have proj (v : V) : (2 : K) • Δ c (Δ c v) = Δ c v := by
    funext g
    change 2 * (v (c * (c * g)) - v (c * g) - (v (c * g) - v g)) = v (c * g) - v g
    rw [← mul_assoc, cc, one_mul]
    exact (show ∀ a b : K, 2 * (a - b - (b - a)) = b - a by decide) _ _
  refine ⟨(2 : K) • (∂ c) ((∂ c) d - δ f), (P₂ minus).smul_mem _ ⟨anti hf.1, anti hf.2⟩, ?_⟩
  rw [map_smul, ← (delta_natural c).2, map_sub, T_grad, sub_zero, ← (delta_natural c).2]
  exact Prod.ext (proj _) (proj _)

include hF

private theorem second_rank :
    finrank K ((P₂ (E 2)).map T ⊓ P₂ B : Submodule K D) ≤ 210 := by
  let S := (P₂ (E 2)).map T ⊓ P₂ B
  have hi : S.map (∂ c) ≤ (P₂ minus).map T := by
    rintro _ ⟨_, ⟨⟨d, hd, rfl⟩, ht⟩, rfl⟩
    exact second_image d hd ht
  have hk : S ⊓ LinearMap.ker (∂ c) ≤ P₂ plus := by
    rw [ker_prodMap]
    exact fun _ h => ⟨⟨h.1.2.1, h.2.1⟩, ⟨h.1.2.2, h.2.2⟩⟩
  have di := (finrank_mono hi).trans (odd_rank hF)
  have dk := finrank_mono hk
  rw [(plus.prodEquiv plus).finrank_eq, finrank_prod] at dk
  have hp := (dim_sign hF).2
  exact show finrank K S ≤ 210 by
    rw [← dimensions S (∂ c)]
    exact Nat.add_le_add di (show _ ≤ 152 by omega)

omit hF in
/-- The nine-step Fibonacci group is infinite. -/
public theorem fibonacci_infinite : ¬ Finite F := by
  intro hf
  exact growth hf (top_rank hf) (second_rank hf) (rest_rank hf)

end

end BurnsPresentation
