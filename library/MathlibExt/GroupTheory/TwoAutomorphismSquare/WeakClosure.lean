/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoAutomorphismSquare.Eigenfunction
public import MathlibExt.GroupTheory.TwoAutomorphismSquare.ThompsonSubgroup

/-!
# Weakly closed squares

Let `T` be a Sylow `2`-subgroup of a finite group `H`, and let `x ∈ T` be an element that commutes
with `T` and whose square commutes with the normalizer of the Thompson subgroup of `T`. We show that
`x ^ 2` is the only conjugate of `x ^ 2` in `T` (`conj_sq_eq_of_mem`).

If `u` is a central element of `T` that is the only conjugate of `u` in `T`, and `t` is a power of
`u` with `t ^ 2 = 1`, then the products of `t` with its conjugates have odd order
(`odd_orderOf_mul_conj_of_weaklyClosed`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwoAutomorphismSquare

open Subgroup

variable {H : Type*} [Group H] {T R Q : Subgroup H} {x y : H}

/-! ### Fusion of central elements -/

-- Every element that conjugates `R` into `T` commutes with `y`.
private def FusionCentral (y : H) (T R : Subgroup H) : Prop :=
  ∀ g, (∀ r ∈ R, g * r * g⁻¹ ∈ T) → Commute g y

-- The normalizer of `Q` commutes with `y`, if `y ∈ Q ≤ T` and `T` contains a Sylow `2`-subgroup of
-- that normalizer.
private def NormalizerCentral (y : H) (T Q : Subgroup H) : Prop :=
  Q ≤ T → y ∈ Q → IsSylowTwo (T ⊓ normalizer (Q : Set H)) (normalizer (Q : Set H)) →
    ∀ g ∈ normalizer (Q : Set H), Commute g y

private theorem normalizer_le_normalizer_centralizer (Q : Subgroup H) :
    normalizer (Q : Set H) ≤ normalizer ((centralizer (Q : Set H) : Subgroup H) : Set H) := by
  rw [le_normalizer_iff]
  intro g hg c hc
  refine mem_centralizer_iff.mpr fun q hq => ?_
  have h1 : g⁻¹ * q * g ∈ Q := by
    simpa using (mem_normalizer_iff.mp (inv_mem hg) q).mp hq
  calc q * (g * c * g⁻¹) = g * ((g⁻¹ * q * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * q * g)) * g⁻¹ := by rw [mem_centralizer_iff.mp hc _ h1]
    _ = g * c * g⁻¹ * q := by group

variable [Finite H]

-- A conjugate `R'` of `R` by an element commuting with `y` for which `T` contains a Sylow
-- `2`-subgroup of the normalizer.
private theorem exists_conj_normalizer (hT : IsSylowTwo T ⊤) (hRT : R ≤ T) (hyR : y ∈ R)
    (hF : FusionCentral y T (T ⊓ normalizer (R : Set H))) :
    ∃ (S : Subgroup H) (a : H) (R' : Subgroup H), Commute a y ∧
      IsSylowTwo S (normalizer (R : Set H)) ∧ (∀ s ∈ S, a * s * a⁻¹ ∈ T) ∧
      Nat.card R' = Nat.card R ∧
      Nat.card (T ⊓ normalizer (R : Set H) : Subgroup H) ≤
        Nat.card (T ⊓ normalizer (R' : Set H) : Subgroup H) ∧
      (NormalizerCentral y T R' → ∀ g ∈ normalizer (R : Set H), Commute g y) := by
  obtain ⟨S, hS1, hS⟩ := exists_isSylowTwo (N := normalizer (R : Set H)) inf_le_right
    (hT.isPGroup.to_inf_left (K := normalizer (R : Set H)))
  obtain ⟨a, -, ha⟩ := hT.exists_conj_mem le_top hS.isPGroup
  have hay : Commute a y := hF a fun r hr => ha r (hS1 hr)
  let f : H →* H := (MulAut.conj a).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj a).injective
  have hN : (normalizer (R : Set H)).map f = normalizer ((R.map f : Subgroup H) : Set H) :=
    map_equiv_normalizer_eq R (MulAut.conj a)
  have hS' : IsSylowTwo (S.map f) (normalizer ((R.map f : Subgroup H) : Set H)) := hN ▸ hS.map hf
  have hST : S.map f ≤ T ⊓ normalizer ((R.map f : Subgroup H) : Set H) :=
    le_inf (by rintro _ ⟨s, hs, rfl⟩; exact ha s hs) hS'.le
  refine ⟨S, a, R.map f, hay, hS, ha, card_map_of_injective hf, ?_, fun hP g hg => ?_⟩
  · refine (card_le_of_le hS1).trans ?_
    rw [← card_map_of_injective hf]
    exact card_le_of_le hST
  · have hfy : f y = y := by
      change a * y * a⁻¹ = y
      rw [hay.eq, mul_inv_cancel_right]
    refine (commute_map_iff hf).mp (hfy.symm ▸ hP ?_ ?_ ?_ _ (hN ▸ mem_map_of_mem f hg))
    · exact (map_mono ((le_inf hRT le_normalizer).trans hS1)).trans (hST.trans inf_le_left)
    · exact hfy ▸ mem_map_of_mem f hyR
    · rwa [← le_antisymm hST (hS'.le_of_isPGroup inf_le_right hT.isPGroup.to_inf_left hST)]

omit [Finite H] in
private theorem mem_inf_normalizer (hyT : ∀ s ∈ T, Commute s y) (hy : y ∈ T) (hR : R ≤ T) :
    y ∈ T ⊓ normalizer (R : Set H) :=
  ⟨hy, centralizer_le_normalizer _ fun s hs => hyT s (hR hs)⟩

-- The form of Alperin's fusion theorem that we need.
private theorem fusionCentral_of_normalizerCentral (hT : IsSylowTwo T ⊤)
    (hyT : ∀ s ∈ T, Commute s y)
    (hy : y ∈ T) (hTn : ∀ g ∈ normalizer (T : Set H), Commute g y) {r : ℕ}
    (hP : ∀ Q : Subgroup H, r ≤ Nat.card Q → NormalizerCentral y T Q) (hr : r ≤ Nat.card R)
    (hRT : R ≤ T) (hyR : y ∈ R) : FusionCentral y T R := by
  by_contra h0
  -- a counterexample of maximal order
  obtain ⟨R, ⟨hr, hRT, hyR, hR⟩, hmax⟩ := Set.exists_max_image
    {R : Subgroup H | r ≤ Nat.card R ∧ R ≤ T ∧ y ∈ R ∧ ¬ FusionCentral y T R}
    (fun R => Nat.card R) (Set.toFinite _) ⟨R, hr, hRT, hyR, h0⟩
  refine hR fun g hg => ?_
  by_cases hTR : R = T
  · subst hTR; exact hTn g (mem_normalizer_fintype hg)
  have hstep : ∀ K < T, Nat.card K = Nat.card R →
      FusionCentral y T (T ⊓ normalizer (K : Set H)) := by
    intro K hK hKR
    have h1 := card_lt_card_inf_normalizer hT.isPGroup hK
    by_contra h2
    have := hmax _ ⟨by omega, inf_le_left, mem_inf_normalizer hyT hy hK.le, h2⟩
    omega
  obtain ⟨S, a, R', hay, hS, ha, hR'c, -, hR'P⟩ :=
    exists_conj_normalizer hT hRT hyR (hstep R (lt_of_le_of_ne hRT hTR) rfl)
  -- the image `K` of `R` under `g`
  let f : H →* H := (MulAut.conj g).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj g).injective
  have hKT : R.map f < T := by
    refine lt_of_le_of_ne (by rintro _ ⟨s, hs, rfl⟩; exact hg s hs) fun h => hTR ?_
    exact eq_of_le_of_card_ge hRT (by rw [← h, card_map_of_injective hf])
  have hN : (normalizer (R : Set H)).map f = normalizer ((R.map f : Subgroup H) : Set H) :=
    map_equiv_normalizer_eq R (MulAut.conj g)
  obtain ⟨n, hn, hnc⟩ := hS.exists_conj_mem
    (P := (T ⊓ normalizer ((R.map f : Subgroup H) : Set H)).comap f)
    (fun p hp => (mem_map_iff_mem hf).mp (hN ▸ (mem_comap.mp hp).2))
    (hT.isPGroup.to_inf_left.comap_of_injective f hf)
  have hb : Commute (a * n * g⁻¹) y := by
    refine hstep _ hKT (card_map_of_injective hf) _ fun m hm => ?_
    have h1 : f (g⁻¹ * m * g) = m := by change g * (g⁻¹ * m * g) * g⁻¹ = m; group
    have h2 := ha _ (hnc (g⁻¹ * m * g) (mem_comap.mpr (h1.symm ▸ hm)))
    rwa [show a * (n * (g⁻¹ * m * g) * n⁻¹) * a⁻¹ = a * n * g⁻¹ * m * (a * n * g⁻¹)⁻¹ by
      group] at h2
  have h1 := hb.inv_left.mul_left (hay.mul_left (hR'P (hP R' (by omega)) n hn))
  rwa [show (a * n * g⁻¹)⁻¹ * (a * n) = g by group] at h1

-- The Thompson subgroup controls the fusion of `x ^ 2`.
private theorem normalizerCentral_sq (hT : IsSylowTwo T ⊤) (hx : x ∈ T) (hxT : ∀ s ∈ T, Commute s x)
    (hJ : ∀ g ∈ normalizer (thompson T : Set H), Commute g (x ^ 2)) (Q : Subgroup H) :
    NormalizerCentral (x ^ 2) T Q := by
  by_contra h0
  -- a counterexample with `T ⊓ N(Q)` of maximal order, and then `Q` of maximal order
  obtain ⟨Q, hQ, hmax⟩ := Set.exists_max_image {Q | ¬ NormalizerCentral (x ^ 2) T Q}
    (fun Q => toLex (Nat.card (T ⊓ normalizer (Q : Set H) : Subgroup H), Nat.card Q))
    (Set.toFinite _) ⟨Q, h0⟩
  refine hQ fun hQT hyQ hS => ?_
  obtain ⟨y, hy⟩ : ∃ y, y = x ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = T ⊓ normalizer (Q : Set H) := ⟨_, rfl⟩
  rw [← hy] at hmax hJ hyQ ⊢
  rw [← hSdef] at hmax hS
  have hyT : ∀ s ∈ T, Commute s y := fun s hs => hy ▸ (hxT s hs).pow_right 2
  have hyT' : y ∈ T := hQT hyQ
  have hTn : ∀ g ∈ normalizer (T : Set H), Commute g y := fun g hg =>
    hJ g (normalizer_le_normalizer_thompson _ hg)
  have hST : S ≤ T := hSdef ▸ inf_le_left
  have hQS : Q ≤ S := hSdef ▸ le_inf hQT le_normalizer
  have hind : ∀ K : Subgroup H, Nat.card S < Nat.card (T ⊓ normalizer (K : Set H) : Subgroup H) ∨
      Nat.card S ≤ Nat.card (T ⊓ normalizer (K : Set H) : Subgroup H) ∧ Nat.card Q < Nat.card K →
      NormalizerCentral y T K := by
    intro K h
    by_contra h'
    have h1 := Prod.Lex.toLex_le_toLex.mp (hmax K h')
    simp only at h1
    omega
  have hF : ∀ R : Subgroup H, Nat.card S ≤ Nat.card R → R ≤ T → y ∈ R → FusionCentral y T R := by
    refine fun R hR hRT hyR => fusionCentral_of_normalizerCentral hT hyT hyT' hTn
      (fun K hK hKT => ?_) hR hRT hyR
    by_cases h : K = T
    · subst h; exact fun _ _ => hTn
    · have := card_lt_card_inf_normalizer hT.isPGroup (lt_of_le_of_ne hKT h)
      exact hind K (Or.inl (by omega)) hKT
  have hC : ∀ R ≤ T, y ∈ R → Nat.card S < Nat.card (T ⊓ normalizer (R : Set H) : Subgroup H) ∨
      Nat.card S ≤ Nat.card (T ⊓ normalizer (R : Set H) : Subgroup H) ∧ Nat.card Q < Nat.card R →
      ∀ g ∈ normalizer (R : Set H), Commute g y := by
    intro R hRT hyR h
    obtain ⟨_, _, R', _, _, _, h1, h2, h3⟩ := exists_conj_normalizer hT hRT hyR
      (hF _ (by omega) inf_le_left (mem_inf_normalizer hyT hyT' hRT))
    exact h3 (hind R' (by omega))
  -- we are done if `N(Q)` has a normal subgroup `E ≥ Q` commuting with `y` with `S ⊓ E` not in `Q`
  have hE : ∀ E ≤ normalizer (Q : Set H), normalizer (Q : Set H) ≤ normalizer (E : Set H) →
      Q ≤ E → (∀ e ∈ E, Commute e y) → ¬ S ⊓ E ≤ Q →
      ∀ g ∈ normalizer (Q : Set H), Commute g y := by
    intro E hEN hNE hQE hEy hne g hg
    obtain ⟨e, he, m, hm, rfl⟩ := hS.exists_eq_mul hEN hNE hg
    have h1 : Q < S ⊓ E := lt_of_le_of_ne (le_inf hQS hQE) fun h => hne h.ge
    have h2 : S ≤ T ⊓ normalizer ((S ⊓ E : Subgroup H) : Set H) :=
      le_inf hST ((le_inf le_normalizer (hS.le.trans hNE)).trans inf_normalizer_le_normalizer_inf)
    exact (hEy e he).mul_left (hC (S ⊓ E) (inf_le_left.trans hST) (h1.le hyQ)
      (Or.inr ⟨card_le_of_le h2, card_lt_of_lt h1⟩) m hm)
  have hnc := normalizer_le_normalizer_centralizer Q
  -- first, `Q` contains the elements of `S` that commute with `Q`
  by_cases hcen : S ⊓ (Q ⊔ centralizer (Q : Set H)) ≤ Q
  swap
  · refine hE _ (sup_le le_normalizer (centralizer_le_normalizer _))
      ((le_inf le_rfl hnc).trans (inf_normalizer_le_normalizer_sup _ _)) le_sup_left
      (fun e he => ?_) hcen
    have h1 : Q ⊔ centralizer (Q : Set H) ≤ centralizer {y} :=
      sup_le (fun q hq => mem_centralizer_singleton_iff.mpr (hyT q (hQT hq)))
        (centralizer_le (by simpa using hyQ))
    exact mem_centralizer_singleton_iff.mp (h1 he)
  have hxQ' : x ∈ centralizer (Q : Set H) := mem_centralizer_iff.mpr fun q hq => hxT q (hQT hq)
  have hxQ : x ∈ Q := hcen
    ⟨hSdef ▸ ⟨hx, centralizer_le_normalizer _ hxQ'⟩, mem_sup_right hxQ'⟩
  -- next, `Q` contains the elements of `S` that commute with the squares of the centre `V` of `Q`
  obtain ⟨V, hV⟩ : ∃ V, V = Q ⊓ centralizer (Q : Set H) := ⟨_, rfl⟩
  have hVQ : V ≤ Q := hV ▸ inf_le_left
  have hxV : x ∈ V := hV ▸ ⟨hxQ, hxQ'⟩
  have hNV : normalizer (Q : Set H) ≤ normalizer (V : Set H) :=
    hV ▸ (le_inf le_rfl hnc).trans inf_normalizer_le_normalizer_inf
  have hQV : Q ≤ centralizer (V : Set H) := le_centralizer_iff.mp (hV ▸ inf_le_right)
  obtain ⟨E, hEdef⟩ : ∃ E, E = normalizer (Q : Set H) ⊓ centralizer {u | ∃ v ∈ V, v ^ 2 = u} :=
    ⟨_, rfl⟩
  have hEmem : ∀ e, e ∈ E ↔ e ∈ normalizer (Q : Set H) ∧ ∀ v ∈ V, Commute e (v ^ 2) := by
    intro e
    rw [hEdef, mem_inf, mem_centralizer_iff]
    refine and_congr_right fun _ => ⟨fun h v hv => (h _ ⟨v, hv, rfl⟩).symm, ?_⟩
    rintro h _ ⟨v, hv, rfl⟩
    exact (h v hv).symm
  by_cases hSE : S ⊓ E ≤ Q
  swap
  · refine hE E (hEdef ▸ inf_le_left) (le_normalizer_iff.mpr fun g hg e he => ?_)
      (fun q hq => (hEmem q).mpr ⟨le_normalizer hq, fun v hv =>
        (show Commute v q from hQV hq v hv).symm.pow_right 2⟩)
      (fun e he => hy ▸ ((hEmem e).mp he).2 x hxV) hSE
    refine (hEmem _).mpr ⟨mul_mem (mul_mem hg ((hEmem e).mp he).1) (inv_mem hg), fun v hv => ?_⟩
    have h1 : g⁻¹ * v * g ∈ V := by
      simpa using (mem_normalizer_iff.mp (hNV (inv_mem hg)) v).mp hv
    have h2 := (((hEmem e).mp he).2 _ h1).map (MulAut.conj g)
    simp only [map_pow, MulAut.conj_apply] at h2
    rwa [show g * (g⁻¹ * v * g) * g⁻¹ = v by group] at h2
  -- so `Q` contains the abelian subgroups of `S` of maximal order
  have hthe : thompson Q = thompson S := thompson_eq_of_forall_le hQS fun A hA =>
    hA.le_of_commute_sq hS.isPGroup (hVQ.trans hQS) (hVQ.trans hQV) (hS.le.trans hNV) hQV
      fun b hb h => hSE ⟨hb, (hEmem b).mpr ⟨hS.le hb, h⟩⟩
  have hNJ : normalizer (Q : Set H) ≤ normalizer (thompson S : Set H) :=
    hthe ▸ normalizer_le_normalizer_thompson Q
  rcases hST.lt_or_eq with hlt | rfl
  · have hxJ : x ∈ thompson S :=
      mem_thompson_of_forall_commute (hQS hxQ) fun s hs => hxT s (hST hs)
    have h1 := (card_lt_card_inf_normalizer hT.isPGroup hlt).trans_le
      (card_le_of_le (inf_le_inf_left T (normalizer_le_normalizer_thompson S)))
    exact fun g hg => hC (thompson S) ((thompson_le S).trans hST) (hy ▸ pow_mem hxJ 2)
      (Or.inl h1) g (hNJ hg)
  · exact fun g hg => hJ g (hNJ hg)

/-- **Weakly closed squares.** Let $T$ be a Sylow $2$-subgroup of a finite group $H$, and let $J(T)$
be the subgroup generated by the abelian subgroups of $T$ of maximal order. Let $x \in T$ commute
with every element of $T$, and suppose that $x^2$ commutes with every element of the normalizer
$N_H(J(T))$. If $g \in H$ and $g x^2 g^{-1} \in T$, then $g x^2 g^{-1} = x^2$. -/
theorem conj_sq_eq_of_mem (hT : IsSylowTwo T ⊤) (hx : x ∈ T) (hxT : ∀ s ∈ T, Commute s x)
    (hJ : ∀ g ∈ normalizer (thompson T : Set H), Commute g (x ^ 2)) {g : H}
    (hg : g * x ^ 2 * g⁻¹ ∈ T) : g * x ^ 2 * g⁻¹ = x ^ 2 := by
  have h1 : FusionCentral (x ^ 2) T (zpowers (x ^ 2)) :=
    fusionCentral_of_normalizerCentral hT (fun s hs => (hxT s hs).pow_right 2) (pow_mem hx 2)
      (fun g hg => hJ g (normalizer_le_normalizer_thompson _ hg)) (r := 0)
      (fun Q _ => normalizerCentral_sq hT hx hxT hJ Q) (Nat.zero_le _)
      (by rw [zpowers_le]; exact pow_mem hx 2) (mem_zpowers _)
  have h2 : Commute g (x ^ 2) := h1 g fun r hr => by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hr
    rw [← conj_zpow]
    exact zpow_mem hg n
  rw [h2.eq, mul_inv_cancel_right]

/-! ### Powers of weakly closed elements -/

/-- **Products with conjugates of a power of a weakly closed element.** Let $T$ be a Sylow
$2$-subgroup of a finite group $H$, and let $u \in T$ be an element that commutes with every element
of $T$ and is the only conjugate of $u$ in $T$. Let $t = u^e$ for a natural number $e$, and suppose
that $t^2 = 1$. Then $t \cdot h t h^{-1}$ has odd order for every $h \in H$. -/
theorem odd_orderOf_mul_conj_of_weaklyClosed (hT : IsSylowTwo T ⊤) {u : H} (hu : u ∈ T)
    (huT : ∀ s ∈ T, Commute s u) (hW : ∀ h, h * u * h⁻¹ ∈ T → h * u * h⁻¹ = u) (e : ℕ)
    (ht : (u ^ e) ^ 2 = 1) (h : H) : Odd (orderOf (u ^ e * (h * u ^ e * h⁻¹))) := by
  obtain ⟨t, htdef⟩ : ∃ t, t = u ^ e := ⟨_, rfl⟩
  rw [← htdef] at ht ⊢
  have htT : t ∈ T := htdef ▸ pow_mem hu e
  have huconj : ∀ a, a * u * a⁻¹ ∈ T → a * t * a⁻¹ = t := by
    intro a ha
    rw [htdef, ← conj_pow, hW a ha]
  obtain ⟨k, hk⟩ := hT.isPGroup ⟨u, hu⟩
  have huk : u ^ 2 ^ k = 1 := congrArg Subtype.val hk
  -- a conjugate `s` of `t` in `T` is `t`: conjugate `u` into the centralizer of `s`
  have h1 : ∀ a, a * t * a⁻¹ ∈ T → a * t * a⁻¹ = t := by
    intro a ha
    obtain ⟨s, hs⟩ : ∃ s, s = a * t * a⁻¹ := ⟨_, rfl⟩
    rw [← hs] at ha ⊢
    have hu' : Commute (a * u * a⁻¹) s := by
      rw [hs, htdef]
      exact ((Commute.refl u).pow_right e).map (MulAut.conj a)
    obtain ⟨S, hS1, hS⟩ := exists_isSylowTwo (N := centralizer {s}) (P := zpowers u)
      (by rw [zpowers_le]; exact mem_centralizer_singleton_iff.mpr (huT s ha).symm)
      (isPGroup_zpowers huk)
    obtain ⟨n, hn, hnS⟩ := hS.exists_conj_mem (P := zpowers (a * u * a⁻¹))
      (by rw [zpowers_le]; exact mem_centralizer_singleton_iff.mpr hu')
      (isPGroup_zpowers (k := k) (by rw [conj_pow, huk]; group))
    obtain ⟨b, -, hb⟩ := hT.exists_conj_mem le_top hS.isPGroup
    have h2 := huconj b (hb u (hS1 (mem_zpowers u)))
    have h3 := huconj (b * n * a) (by
      have := hb _ (hnS _ (mem_zpowers _))
      rwa [show b * (n * (a * u * a⁻¹) * n⁻¹) * b⁻¹ = b * n * a * u * (b * n * a)⁻¹ by
        group] at this)
    have h4 : n * s * n⁻¹ = s := by
      rw [(mem_centralizer_singleton_iff.mp hn).eq, mul_inv_cancel_right]
    have h5 : b * s * b⁻¹ = b * t * b⁻¹ := by
      calc b * s * b⁻¹ = b * (n * s * n⁻¹) * b⁻¹ := by rw [h4]
        _ = b * n * a * t * (b * n * a)⁻¹ := by rw [hs]; group
        _ = b * t * b⁻¹ := by rw [h3, h2]
    exact mul_left_cancel (mul_right_cancel h5)
  -- a conjugate of `t` that lies in a `2`-subgroup with `t` is `t`
  have h2 : ∀ P : Subgroup H, IsPGroup 2 P → t ∈ P → ∀ a, a * t * a⁻¹ ∈ P → a * t * a⁻¹ = t := by
    intro P hP htP a ha
    obtain ⟨b, -, hb⟩ := hT.exists_conj_mem le_top hP
    have h3 := h1 b (hb t htP)
    have h4 : b * (a * t * a⁻¹) * b⁻¹ = b * a * t * (b * a)⁻¹ := by group
    have h5 := h1 (b * a) (h4 ▸ hb _ ha)
    exact mul_left_cancel (mul_right_cancel ((h4.trans h5).trans h3.symm))
  -- apply this to the `2`-part of `c = t * t ^ h`
  obtain ⟨c, hc⟩ : ∃ c, c = t * (h * t * h⁻¹) := ⟨_, rfl⟩
  rw [← hc]
  have htc : t * c * t⁻¹ = c⁻¹ := hc ▸ conj_mul_eq_inv ht
    (by rw [conj_pow, ht, mul_one, mul_inv_cancel])
  obtain ⟨a, m, ⟨i, hi⟩, ham⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos c).ne'
  have hcm : (c ^ m) ^ 2 ^ a = 1 := by rw [← pow_mul, mul_comm, ← ham, pow_orderOf_eq_one]
  have h3 : ((c ^ i)⁻¹ * h) * t * ((c ^ i)⁻¹ * h)⁻¹ = t * c ^ m := by
    calc ((c ^ i)⁻¹ * h) * t * ((c ^ i)⁻¹ * h)⁻¹
        = (c ^ i)⁻¹ * (t⁻¹ * (t * (h * t * h⁻¹))) * c ^ i := by group
      _ = (t * c ^ i * t⁻¹) * t⁻¹ * c * c ^ i := by rw [← hc, ← conj_pow (a := t), htc]; group
      _ = t * c ^ i * (t ^ 2)⁻¹ * c * c ^ i := by group
      _ = t * c ^ m := by
          rw [ht, inv_one, mul_one, mul_assoc, mul_assoc, ← pow_succ', ← pow_add, hi]
          congr 2; ring
  have hP : IsPGroup 2 (zpowers (c ^ m) ⊔ zpowers t : Subgroup H) := by
    refine (isPGroup_zpowers hcm).to_sup_of_normal_left' (isPGroup_zpowers (k := 1)
      (by simpa using ht)) ?_
    rw [zpowers_le]
    refine mem_normalizer_fintype fun s hs => ?_
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hs
    rw [← conj_zpow, ← conj_pow, htc, inv_pow]
    exact zpow_mem (inv_mem (mem_zpowers _)) k
  have h4 := h2 _ hP (mem_sup_right (mem_zpowers t)) ((c ^ i)⁻¹ * h) (by
    rw [h3]
    exact mul_mem (mem_sup_right (mem_zpowers t)) (mem_sup_left (mem_zpowers _)))
  rw [h3] at h4
  exact (show Odd m from ⟨i, hi⟩).of_dvd_nat (orderOf_dvd_of_pow_eq_one (mul_eq_left.mp h4))

end MathlibExt.GroupTheory.TwoAutomorphismSquare
