/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustNear
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The residue classes of integer points counted by the near-zero lower bound
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open MvPolynomial Jets Finset Residues

variable {d n : ℕ}

/-- Exponent at `p`: `k` up to `w`, `1` beyond. -/
def ex' (w k p : ℕ) : ℕ := if p ≤ w then k else 1

/-- Primes up to `Q₁`. -/
abbrev PIdx (Q₁ : ℕ) := ↥(Nat.primesLE Q₁)

/-- The modulus at a prime. -/
abbrev modA (w k : ℕ) {Q₁ : ℕ} (p : PIdx Q₁) : ℕ := p.1 ^ ex' w k p.1

/-- Every index in `PIdx Q₁` represents a prime. -/
lemma pidx_prime {Q₁ : ℕ} (p : PIdx Q₁) : p.1.Prime := Nat.prime_of_mem_primesLE p.2

/-- Every prime indexed by `PIdx Q₁` is at most `Q₁`. -/
lemma pidx_le {Q₁ : ℕ} (p : PIdx Q₁) : p.1 ≤ Q₁ := Nat.le_of_mem_primesLE p.2

private instance modA_neZero (w k : ℕ) {Q₁ : ℕ} (p : PIdx Q₁) : NeZero (modA w k p) :=
  ⟨pow_ne_zero _ (pidx_prime p).ne_zero⟩

private lemma modA_coprime (w k : ℕ) {Q₁ : ℕ} :
    Pairwise (Function.onFun Nat.Coprime (modA (Q₁ := Q₁) w k)) := by
  intro p q hpq
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (pidx_prime p) (pidx_prime q)).mpr
    fun h => hpq (Subtype.ext h))

/-- The product of the moduli `modA w k p` over `PIdx Q₁` is nonzero. -/
instance prod_modA_neZero (w k Q₁ : ℕ) : NeZero (∏ p : PIdx Q₁, modA w k p) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun p _ => (modA_neZero w k p).out⟩

/-- The condition at a prime: not divisible by `p`, and a zero modulo `p ^ k` when `p ≤ w`. -/
def Cond (a : Vec d n) (w k : ℕ) {Q₁ : ℕ} (p : PIdx Q₁)
    (s : Fin (n + 1) → ZMod (modA w k p)) : Prop :=
  Medium.NzP p.1 (ex' w k p.1) s ∧ (p.1 ≤ w → valAt (residue d n (modA w k p) a) s = 0)

open Classical in
/-- The residue classes of points counted by the near-zero lower bound. -/
noncomputable def resSet (a : Vec d n) (w k Q₁ : ℕ) :
    Finset (Fin (n + 1) → ZMod (∏ p : PIdx Q₁, modA w k p)) :=
  univ.filter fun r => ∀ p : PIdx Q₁, Cond a w k p
    (fun l => ZMod.castHom (dvd_prod_of_mem (modA w k) (mem_univ p)) _ (r l))

open Classical in
private lemma card_resSet (a : Vec d n) (w k Q₁ : ℕ) :
    #(resSet a w k Q₁) = ∏ p : PIdx Q₁, #(univ.filter (Cond a w k p)) :=
  FanoBox.card_crt (modA w k) (modA_coprime w k) (n + 1) (Cond a w k)

private lemma val_castHom_eq {q q' : ℕ} [NeZero q] (h : q' = q) (x : ZMod q) :
    (ZMod.castHom (dvd_of_eq h) (ZMod q') x).val = x.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [h]; exact ZMod.val_lt x

/-- For equal nonzero moduli, the first count is at most the second if the canonical cast sends
every vector satisfying the first predicate to one satisfying the second. -/
private lemma card_le_transfer {q q' N : ℕ} [NeZero q] [NeZero q'] (h : q' = q)
    (P : (Fin N → ZMod q) → Prop) (P' : (Fin N → ZMod q') → Prop) [DecidablePred P]
    [DecidablePred P']
    (hP : ∀ s, P s → P' fun l => ZMod.castHom (dvd_of_eq h) (ZMod q') (s l)) :
    #(univ.filter P) ≤ #(univ.filter P') := by
  refine card_le_card_of_injOn (fun s l => ZMod.castHom (dvd_of_eq h) (ZMod q') (s l))
    (fun s hs => mem_filter.mpr ⟨mem_univ _, hP s (mem_filter.mp hs).2⟩) ?_
  intro s _ s' _ hss'
  funext l
  have h1 := congrArg ZMod.val (congrFun hss' l)
  simp only at h1
  rw [val_castHom_eq h, val_castHom_eq h] at h1
  exact ZMod.val_injective _ h1

open Classical in
private lemma card_cond_small (a : Vec d n) {w k Q₁ : ℕ} (p : PIdx Q₁) [Fact p.1.Prime]
    (hp : p.1 ≤ w) :
    Medium.lcount p.1 k a ≤ (#(univ.filter (Cond a w k p)) : ℝ) := by
  have : NeZero (p.1 ^ k) := ⟨pow_ne_zero _ (pidx_prime p).ne_zero⟩
  have he : modA w k p = p.1 ^ k := by unfold modA ex'; rw [ite_eq_left hp]
  unfold Medium.lcount
  exact_mod_cast card_le_transfer he _ _ fun s hs => by
    obtain ⟨⟨l, hl⟩, hv⟩ := hs
    refine ⟨⟨l, by
      have e1 := val_castHom_eq he (s l)
      dsimp only
      erw [e1]; exact hl⟩, fun _ => ?_⟩
    have e2 : (ZMod.castHom (dvd_of_eq he) (ZMod (modA w k p))) ∘ residue d n (p.1 ^ k) a =
        residue d n (modA w k p) a := by
      funext m; exact map_intCast _ _
    have := Jets.map_val (ZMod.castHom (dvd_of_eq he) (ZMod (modA w k p)))
      (residue d n (p.1 ^ k) a) s
    rw [hv, map_zero, e2] at this
    exact this.symm

open Classical in
private lemma card_cond_large (a : Vec d n) {w k Q₁ : ℕ} (p : PIdx Q₁) (hp : w < p.1) :
    (p.1 : ℝ) ^ (n + 1) - 1 ≤ (#(univ.filter (Cond a w k p)) : ℝ) := by
  have : Fact p.1.Prime := ⟨pidx_prime p⟩
  have he : modA w k p = p.1 := by unfold modA ex'; rw [ite_eq_right (by omega), pow_one]
  have hnle : ¬ p.1 ≤ w := by omega
  have hc := card_le_transfer he (fun v : Fin (n + 1) → ZMod p.1 => v ≠ 0)
    (Cond a w k p) fun v hv => by
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hv
      refine ⟨⟨l, ?_⟩, fun h => absurd h hnle⟩
      have e1 := val_castHom_eq he (v l)
      dsimp only
      erw [e1, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      exact (ZMod.val_ne_zero _).mpr hl
  have hfilt : (univ.filter fun v : Fin (n + 1) → ZMod p.1 => v ≠ 0) = univ.erase 0 := by
    ext v; simp
  rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hc
  have h1 : 1 ≤ p.1 ^ (n + 1) := Nat.one_le_pow _ _ (pidx_prime p).pos
  have : (((p.1 ^ (n + 1) - 1 : ℕ)) : ℝ) = (p.1 : ℝ) ^ (n + 1) - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [← this]
  exact_mod_cast hc

private lemma red_mem_resSet {a : Vec d n} {w k Q₁ : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : FanoBox.red (∏ p : PIdx Q₁, modA w k p) x ∈ resSet a w k Q₁) (p : PIdx Q₁) :
    Cond a w k p (FanoBox.red (modA w k p) x) := by
  classical
  have := (mem_filter.mp hx).2 p
  have e : (fun l => ZMod.castHom (dvd_prod_of_mem (modA w k) (mem_univ p)) _
      (FanoBox.red (∏ p : PIdx Q₁, modA w k p) x l)) = FanoBox.red (modA w k p) x := by
    funext l; exact map_intCast _ _
  rw [e] at this
  exact this

/-- For `k ≥ 1`, if `x` reduces into `resSet a w k Q₁`, no prime up to `Q₁` divides all its
coordinates. -/
lemma not_dvd_of_resSet {a : Vec d n} {w k Q₁ : ℕ} (hk : 1 ≤ k) {x : Fin (n + 1) → ℤ}
    (hx : FanoBox.red (∏ p : PIdx Q₁, modA w k p) x ∈ resSet a w k Q₁) :
    ∀ q : ℕ, q.Prime → q ≤ Q₁ → ∃ l, ¬ (q : ℤ) ∣ x l := by
  intro q hq hqQ
  have hmem : q ∈ (Finset.range (Q₁ + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  obtain ⟨⟨l, hl⟩, -⟩ := red_mem_resSet hx ⟨q, hmem⟩
  refine ⟨l, fun hdvd => hl ?_⟩
  have := modA_neZero w k (⟨q, hmem⟩ : PIdx Q₁)
  have hqd : q ∣ modA w k (⟨q, hmem⟩ : PIdx Q₁) := by
    unfold modA
    exact dvd_pow_self _ (by unfold ex'; split_ifs <;> omega)
  have h1 : ZMod.castHom hqd (ZMod q) (FanoBox.red (modA w k (⟨q, hmem⟩ : PIdx Q₁)) x l) = 0 := by
    simp only [FanoBox.red, map_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h1
  exact Nat.mod_eq_zero_of_dvd h1

/-- For `w ≤ Q₁`, if `x` reduces into `resSet a w k Q₁`, then `modulus w k` divides the value at
`x`. -/
lemma dvd_of_resSet {a : Vec d n} {w k Q₁ : ℕ} (hw : w ≤ Q₁) {x : Fin (n + 1) → ℤ}
    (hx : FanoBox.red (∏ p : PIdx Q₁, modA w k p) x ∈ resSet a w k Q₁) :
    (modulus w k : ℤ) ∣ ev d n a x := by
  unfold modulus
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq').mpr hpq))
  · obtain ⟨hpr, hpp⟩ := Finset.mem_filter.mp hp
    have hpw : p ≤ w := by have := Finset.mem_range.mp hpr; omega
    have hmem : p ∈ (Finset.range (Q₁ + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    obtain ⟨-, hv⟩ := red_mem_resSet hx ⟨p, hmem⟩
    have h1 := hv hpw
    rw [show FanoBox.red (modA w k (⟨p, hmem⟩ : PIdx Q₁)) x =
      fun l => ((x l : ℤ) : ZMod (modA w k (⟨p, hmem⟩ : PIdx Q₁))) from rfl, valAt_red,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have he : modA w k (⟨p, hmem⟩ : PIdx Q₁) = p ^ k := by
      change p ^ ex' w k p = p ^ k
      unfold ex'; rw [ite_eq_left hpw]
    rw [he] at h1
    exact_mod_cast h1

open Classical in
/-- The residue-set cardinality is at least the product of the local counts for primes
`p ≤ min w Q₁` times the product of `p^(n+1) - 1` for primes `w < p ≤ Q₁`. -/
lemma card_resSet_ge (a : Vec d n) (w k Q₁ : ℕ) :
    (∏ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w),
        @Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a) *
      ∏ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => ¬ p.1 ≤ w), ((p.1 : ℝ) ^ (n + 1) - 1) ≤
      (#(resSet a w k Q₁) : ℝ) := by
  rw [card_resSet, Nat.cast_prod, ← Finset.prod_filter_mul_prod_filter_not univ
    (fun p : PIdx Q₁ => p.1 ≤ w)]
  have hpos : ∀ p : PIdx Q₁, ¬ p.1 ≤ w → 0 ≤ (p.1 : ℝ) ^ (n + 1) - 1 := by
    intro p _
    have : (1 : ℝ) ≤ (p.1 : ℝ) ^ (n + 1) :=
      one_le_pow₀ (by exact_mod_cast (pidx_prime p).one_lt.le)
    linarith
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun p hp => hpos p (Finset.mem_filter.mp hp).2)
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · refine Finset.prod_le_prod₀ (fun p _ => ?_) fun p hp => ?_
    · unfold Medium.lcount; positivity
    · have : Fact p.1.Prime := ⟨pidx_prime p⟩
      exact card_cond_small a p (Finset.mem_filter.mp hp).2
  · refine Finset.prod_le_prod₀ (fun p hp => hpos p (Finset.mem_filter.mp hp).2) fun p hp => ?_
    exact card_cond_large a p (by have := (Finset.mem_filter.mp hp).2; omega)

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
