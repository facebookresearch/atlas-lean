/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A coprime automorphism fixing a prime-order element's centralizer

We realize Podufalov's example on the Suzuki ovoid over `𝔽₈`. A point, a translation and a
scalar give unique coordinates for each permutation in the group. The action is doubly
transitive. Any nontrivial normal subgroup is therefore transitive and has index dividing
448; its quotient kills the two generators of order five. This permutation-group argument
also appears for a different group in the module
`MathlibExt.GroupTheory.TotientSumSimplicityKourovka19Problem25`.

Three points determining a permutation lie on the same orbit of the chosen element `τ`.
A permutation commuting with `τ` is thus determined by just the image of infinity. Checking
these 65 possibilities shows that the field automorphism fixes the centralizer pointwise.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.23 (G.
Glauberman). UnsolvedMath record UM-00700233 (`KOU-4.23`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAutomorphismCentralizerKourovka4Problem23Wanted

/-- Kourovka 4.23 (G. Glauberman): let `G` be a finite simple group, `τ ∈ G` an element of prime
order and `α` an automorphism of `G` whose order is coprime to `|G|`. If `α` centralizes
`C_G(τ)` (fixes each element commuting with `τ`), then `α = 1`. -/
def coprimeAutomorphismCentralizingCentralizerTrivial : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (τ : G) (α : MulAut G), IsSimpleGroup G →
    (orderOf τ).Prime → Nat.Coprime (orderOf α) (Nat.card G) →
    (∀ g : G, g * τ = τ * g → α g = g) → α = 1

-- Check the finite certificates sequentially to bound peak kernel memory.
set_option Elab.async false

private abbrev F := Fin 8
private abbrev Aff := F × F
private abbrev Point := Option Aff
private abbrev Perm := Equiv.Perm Point
private abbrev K := Fin 7
private abbrev Code := Point × Aff × K
private abbrev origin : Point := some (0, 0)
private abbrev unitPoint : Point := some (1, 0)

-- Three bits are the coefficients of a polynomial modulo X³ + X + 1.
private def addF (a b : F) : F := Fin.ofNat 8 (a.val ^^^ b.val)

-- Each three-bit digit is one reduced polynomial. In the multiplication table,
-- digit 8a + b is ab; successive basis rows multiply by X modulo X³ + X + 1.
private def digit (table i : ℕ) : F := Fin.ofNat 8 (table >>> (3 * i))

private def mulF (a b : F) : F :=
  digit 0x73157889d3f0cfa868356ee0467b98bcbd10fac688000000 (8 * a.val + b.val)

private def sq (a : F) := digit 0x6beb08 a.val
private def sigma (a : F) := digit 0xb1af88 a.val
private def invF (a : F) := digit 0x8d7d48 a.val
private def fifth (a : F) := digit 0xd635c8 a.val
private def scalar (k : K) : F := k.succ
private def indexOf (x : F) : K := Fin.ofNat 7 (x.val - 1)

private local instance : Std.Associative addF := ⟨by decide +kernel⟩
private local instance : Std.Commutative addF := ⟨by decide +kernel⟩

-- S(a,b) acts by left translation on the affine chart; none is infinity.
private def tr (u v : Aff) : Aff :=
  (addF u.1 v.1, addF (addF u.2 v.2) (mulF v.1 (sigma u.1)))

private def negTr (u : Aff) : Aff := (u.1, addF u.2 (fifth u.1))

private lemma tr_assoc (u v w : Aff) : tr u (tr v w) = tr (tr u v) w := by
  have hs : ∀ a b, sigma (addF a b) = addF (sigma a) (sigma b) := by decide +kernel
  have hl : ∀ a b c, mulF (addF a b) c = addF (mulF a c) (mulF b c) := by decide +kernel
  have hr : ∀ a b c, mulF a (addF b c) = addF (mulF a b) (mulF a c) := by decide +kernel
  apply Prod.ext <;> simp only [tr, hs, hl, hr] <;> ac_rfl

private def U (u : Aff) : Perm where
  toFun := Option.map (tr u)
  invFun := Option.map (tr (negTr u))
  left_inv := (by decide +kernel : ∀ (u : Aff) (x : Point),
    (x.map (tr u)).map (tr (negTr u)) = x) u
  right_inv := (by decide +kernel : ∀ (u : Aff) (x : Point),
    (x.map (tr (negTr u))).map (tr u) = x) u

private def scale (k : F) (v : Aff) : Aff := (mulF k v.1, mulF (fifth k) v.2)

private def D (j : K) : Perm where
  toFun := Option.map (scale (scalar j))
  invFun := Option.map (scale (invF (scalar j)))
  left_inv := (by decide +kernel : ∀ (j : K) (x : Point),
    (x.map (scale (scalar j))).map (scale (invF (scalar j))) = x) j
  right_inv := (by decide +kernel : ∀ (j : K) (x : Point),
    (x.map (scale (invF (scalar j)))).map (scale (scalar j)) = x) j

-- Reversing [1:a:b:n] gives [n:b:a:1], where n = a⁶ + ab + b⁴.
private def reversePoint : Point → Point
  | none => origin
  | some (a, b) =>
    let n := addF (addF (invF a) (mulF a b)) (sigma b)
    if n = 0 then none else some (mulF b (invF n), mulF a (invF n))

private def W : Perm where
  toFun := reversePoint
  invFun := reversePoint
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def rep : Point → Perm
  | none => 1
  | some u => U u * W

private def form (c : Code) : Perm := rep c.1 * (U c.2.1 * D c.2.2)

-- Strip the coset representative, then the translation. The remaining scalar
-- is read off from the image of (1,0).
private def decode (p q r : Point) : Code :=
  let u := ((rep p).symm q).getD (0, 0)
  let v := ((U u).symm ((rep p).symm r)).getD (0, 0)
  (p, u, indexOf v.1)

private def code (g : Perm) := decode (g none) (g origin) (g unitPoint)

private def tauPerm := U (0, 1) * W
private def gen (b : Bool) : Perm := if b then D 1 * tauPerm * (D 1)⁻¹ else tauPerm
private def sz : Subgroup Perm := Subgroup.closure (Set.range gen)

private lemma gen_mem (b : Bool) : gen b ∈ sz := Subgroup.subset_closure ⟨b, rfl⟩

-- A binary positive word, least significant letter first, with terminal digit 1.
private def word : ℕ → ℕ → Perm
  | 0, _ => 1
  | n + 1, bits => if bits < 2 then 1 else gen (bits % 2 == 1) * word n (bits / 2)

private lemma word_mem (n bits : ℕ) : word n bits ∈ sz := by
  induction n generalizing bits with
  | zero => exact sz.one_mem
  | succ n ih =>
    simp only [word]
    split
    · exact sz.one_mem
    · exact sz.mul_mem (gen_mem _) (ih _)

-- Three short words suffice: the Weyl involution, a primitive scalar and S(1,0).
private lemma w_mem : W ∈ sz := by
  have h : W = word 12 4791 := Equiv.ext (by decide +kernel)
  rw [h]
  exact word_mem _ _

private lemma primitive_mem : D 1 ∈ sz := by
  have h : D 1 = word 11 2860 := Equiv.ext (by decide +kernel)
  rw [h]
  exact word_mem _ _

private lemma root_mem : U (1, 0) ∈ sz := by
  have h : U (1, 0) = word 15 39503 := Equiv.ext (by decide +kernel)
  rw [h]
  exact word_mem _ _

private def logF (a : F) : ℕ := (#[0, 0, 1, 3, 2, 6, 4, 5] : Array ℕ)[a.val]!

private lemma d_mem (j : K) : D j ∈ sz := by
  have h : ∀ j x, D j x = (D 1 ^ logF (scalar j)) x := by decide +kernel
  rw [Equiv.ext (h j)]
  exact sz.pow_mem primitive_mem _

private def root (a : F) : Perm :=
  if a = 0 then 1 else D (indexOf a) * U (1, 0) * (D (indexOf a))⁻¹

private lemma roots_mem (a : F) : root a ∈ sz := by
  unfold root
  split
  · exact sz.one_mem
  · exact sz.mul_mem (sz.mul_mem (d_mem _) root_mem) (sz.inv_mem (d_mem _))

-- S(c,0)² = S(0,c⁵), and cubing inverts the fifth power on the nonzero scalars.
private lemma u_mem (u : Aff) : U u ∈ sz := by
  have h : ∀ (u : Aff) (x : Point), U u x =
      (root u.1 * root (mulF (sq u.2) u.2) ^ 2) x := by decide +kernel
  rw [Equiv.ext (h u)]
  exact sz.mul_mem (roots_mem _) (sz.pow_mem (roots_mem _) _)

private lemma rep_mem (p : Point) : rep p ∈ sz := by
  cases p with
  | none => exact sz.one_mem
  | some u => exact sz.mul_mem (u_mem u) w_mem

private lemma form_mem (c : Code) : form c ∈ sz :=
  sz.mul_mem (rep_mem _) (sz.mul_mem (u_mem _) (d_mem _))

private lemma u_mul (u v : Aff) : U u * U v = U (tr u v) := by
  apply Equiv.ext
  rintro (_ | x)
  · rfl
  · exact congrArg some (tr_assoc u v x)

private lemma d_mul (j k : K) : D j * D k = D (indexOf (mulF (scalar j) (scalar k))) :=
  Equiv.ext ((by decide +kernel : ∀ j k x,
    D j (D k x) = D (indexOf (mulF (scalar j) (scalar k))) x) j k)

private lemma d_u (j : K) (u : Aff) : D j * U u = U (scale (scalar j) u) * D j := by
  have hd : ∀ a b c, mulF a (addF b c) = addF (mulF a b) (mulF a c) := by decide +kernel
  have ht : ∀ k b a, mulF (fifth k) (mulF b (sigma a)) =
      mulF (mulF k b) (sigma (mulF k a)) := by decide +kernel
  apply Equiv.ext
  rintro (_ | v)
  · rfl
  · change some (scale (scalar j) (tr u v)) = some (tr (scale (scalar j) u) (scale (scalar j) v))
    simp only [scale, tr, hd, ht]

private lemma borel_mul (u v : Aff) (j k : K) :
    (U u * D j) * (U v * D k) =
      U (tr u (scale (scalar j) v)) * D (indexOf (mulF (scalar j) (scalar k))) := by
  rw [mul_assoc, ← mul_assoc (D j), d_u, mul_assoc (U (scale _ _)), ← mul_assoc, u_mul, d_mul]

private def signed (s b : Bool) : Perm := if s then (gen b)⁻¹ else gen b

private lemma step_rep (s b : Bool) (p : Point) :
    signed s b * rep p = form (code (signed s b * rep p)) := by
  apply Equiv.ext
  have h : ∀ s b p x, (signed s b * rep p) x = form (code (signed s b * rep p)) x := by
    intro s b
    cases s <;> cases b <;> decide +kernel
  exact h s b p

private lemma step_form (s b : Bool) (c : Code) : ∃ d, signed s b * form c = form d := by
  obtain ⟨p, u, j⟩ := c
  generalize hd : code (signed s b * rep p) = d
  obtain ⟨q, v, k⟩ := d
  refine ⟨(q, tr v (scale (scalar k) u), indexOf (mulF (scalar k) (scalar j))), ?_⟩
  change signed s b * (rep p * _) = _
  rw [← mul_assoc, step_rep, hd]
  change (rep q * (U v * D k)) * (U u * D j) = _
  rw [mul_assoc, borel_mul]
  rfl

private lemma cover {g : Perm} (hg : g ∈ sz) : ∃ c, g = form c := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨(none, (0, 0), 0), Equiv.ext (by decide +kernel)⟩
  | mul_left x hx y _ ih =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := ih
    exact step_form false b c
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := ih
    exact step_form true b c

private lemma decode_form (c : Code) : code (form c) = c := by
  obtain ⟨p, u, k⟩ := c
  have hr : ∀ p, rep p none = p := by decide +kernel
  have hu : ∀ u, U u origin = some u := by decide +kernel
  have hd : ∀ k, D k origin = origin := by decide +kernel
  have hk : ∀ k, indexOf ((D k unitPoint).getD (0, 0)).1 = k := by decide +kernel
  change decode (rep p none) (rep p (U u (D k origin))) (rep p (U u (D k unitPoint))) = _
  rw [hr, hd, hu]
  simp only [decode, Equiv.symm_apply_apply, Option.getD_some, hk]

private lemma reconstruct {g : Perm} (h : g ∈ sz) : form (code g) = g := by
  obtain ⟨c, rfl⟩ := cover h
  rw [decode_form]

private lemma card_sz : Nat.card sz = 29120 := by
  let e : sz ≃ Code := {
    toFun := fun g => code g.val
    invFun := fun c => ⟨form c, form_mem c⟩
    left_inv := fun g => Subtype.ext (reconstruct g.property)
    right_inv := decode_form }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [Code, Point, Aff, F, K]

private lemma pair_rep (p q : Point) (hpq : p ≠ q) :
    ∃ g : sz, g.val none = p ∧ g.val origin = q := by
  let u := ((rep p).symm q).getD (0, 0)
  refine ⟨⟨rep p * U u, sz.mul_mem (rep_mem p) (u_mem u)⟩, ?_⟩
  exact (by decide +kernel : ∀ p q : Point, p ≠ q →
    let g := rep p * U (((rep p).symm q).getD (0, 0))
    g none = p ∧ g origin = q) p q hpq

private lemma two_transitive : MulAction.IsMultiplyPretransitive sz Point 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro p q r s hpq hrs
  obtain ⟨a, hp, hq⟩ := pair_rep p q hpq
  obtain ⟨b, hr, hs⟩ := pair_rep r s hrs
  exact ⟨b * a⁻¹, show b.val (a.val.symm p) = r by rwa [← hp, Equiv.symm_apply_apply],
    show b.val (a.val.symm q) = s by rwa [← hq, Equiv.symm_apply_apply]⟩

private lemma simple_sz : IsSimpleGroup sz := by
  have : Nontrivial sz := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_sz]; decide)
  have := MulAction.isPreprimitive_of_is_two_pretransitive two_transitive
  constructor
  intro N hN
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  have hfix : MulAction.fixedPoints N Point ≠ Set.univ := by
    intro he
    apply h
    apply N.eq_bot_iff_forall.mpr
    intro g hg
    exact Subtype.ext (Equiv.ext fun p => Set.eq_univ_iff_forall.mp he p ⟨g, hg⟩)
  have := MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  have horb := MulAction.orbit_eq_univ N (none : Point)
  have hc := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup N (none : Point))
  rw [Nat.card_prod, horb, Nat.card_univ] at hc
  have hi := N.index_mul_card
  have hpt : Nat.card Point = 65 := by simp [Nat.card_eq_fintype_card, Point, Aff, F]
  rw [← hc, ← mul_left_comm, card_sz, hpt] at hi
  have hdiv : N.index ∣ 448 := ⟨Nat.card (MulAction.stabilizer N (none : Point)), by omega⟩
  have hk (b : Bool) : (⟨gen b, gen_mem b⟩ : sz) ∈ N := by
    let z : sz := ⟨gen b, gen_mem b⟩
    have hz : z ^ 5 = 1 := Subtype.ext (Equiv.ext
      ((by decide +kernel : ∀ b x, (gen b ^ 5) x = x) b))
    have hco := (show Nat.Coprime 448 5 by decide).of_dvd hdiv (orderOf_dvd_of_pow_eq_one hz)
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hco
    change z ∈ N
    rw [← hk]
    exact N.pow_mem (N.pow_index_mem z) k
  have hle : sz ≤ N.map sz.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨b, rfl⟩
    exact ⟨_, hk b, rfl⟩
  apply top_unique
  intro g _
  obtain ⟨w, hw, he⟩ := hle g.property
  exact Subtype.ext he ▸ hw

private def frobPoint := Option.map (fun v : Aff => (sq v.1, sq v.2))

private def frob : Perm where
  toFun := frobPoint
  invFun := frobPoint ∘ frobPoint
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def twist : MulAut Perm := MulAut.conj frob

private lemma twist_mem {g : Perm} (h : g ∈ sz) : twist g ∈ sz := by
  have hle : sz ≤ sz.comap twist.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨b, rfl⟩
    change twist (gen b) ∈ sz
    have he : ∀ b x, twist (gen b) x = form (code (twist (gen b))) x := by decide +kernel
    rw [Equiv.ext (he b)]
    exact form_mem _
  exact hle h

private lemma twist_cube (g : Perm) : twist (twist (twist g)) = g := by
  have h : frob ^ 3 = 1 := Equiv.ext (by decide +kernel)
  change frob * (frob * (frob * g * frob⁻¹) * frob⁻¹) * frob⁻¹ = g
  calc
    _ = frob ^ 3 * g * (frob ^ 3)⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
    _ = g := by simp [h]

private def alpha : MulAut sz where
  toFun g := ⟨twist g.val, twist_mem g.property⟩
  invFun g := ⟨twist (twist g.val), twist_mem (twist_mem g.property)⟩
  left_inv g := Subtype.ext (twist_cube g.val)
  right_inv g := Subtype.ext (twist_cube g.val)
  map_mul' g h := Subtype.ext (map_mul twist g.val h.val)

private lemma alpha_ne : alpha ≠ 1 := by
  intro h
  let d : sz := ⟨D 1, d_mem 1⟩
  have he := congrArg (fun f : MulAut sz => (f d).val unitPoint) h
  exact (by decide +kernel : twist (D 1) unitPoint ≠ D 1 unitPoint) he

private lemma alpha_order : orderOf alpha = 3 := by
  apply orderOf_eq_prime _ alpha_ne
  apply MulEquiv.ext
  intro g
  exact Subtype.ext (twist_cube g.val)

private def tau : sz := ⟨gen false, gen_mem false⟩

private lemma tau_order : orderOf tau = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · exact Subtype.ext (Equiv.ext (by decide +kernel : ∀ x, (tauPerm ^ 5) x = x))
  · intro h
    exact (by decide : tauPerm none ≠ none) (congrArg (fun z : sz => z.val none) h)

-- The three base points are infinity and its fourth and third iterates under τ.
private def candidate (p : Point) := form (decode p ((tauPerm ^ 4) p) ((tauPerm ^ 3) p))

private lemma fixes_centralizer (g : sz) (hg : g * tau = tau * g) : alpha g = g := by
  have comm : Commute g.val tauPerm := congrArg Subtype.val hg
  have equivariant (n : ℕ) : g.val ((tauPerm ^ n) none) = (tauPerm ^ n) (g.val none) :=
    DFunLike.congr_fun (comm.pow_right n).eq none
  have h0 : (tauPerm ^ 4) none = origin := by decide +kernel
  have h1 : (tauPerm ^ 3) none = unitPoint := by decide +kernel
  have hc : g.val = candidate (g.val none) := by
    calc
      g.val = form (code g.val) := (reconstruct g.property).symm
      _ = candidate (g.val none) := by
        unfold code candidate
        rw [← equivariant, ← equivariant, h0, h1]
  have atInf : candidate (g.val none) (tauPerm none) = tauPerm (g.val none) := by
    rw [← hc]
    exact DFunLike.congr_fun comm.eq none
  have check : ∀ p, candidate p (tauPerm none) = tauPerm p →
      ∀ x, twist (candidate p) x = candidate p x := by decide +kernel
  apply Subtype.ext
  change twist g.val = g.val
  exact (congrArg twist hc).trans ((Equiv.ext (check _ atInf)).trans hc.symm)

/--
Resolved false: the Kourovka Archive answers 4.23 "Not always", with the example `G = Sz(8)`, `|τ| =
5`, `|α| = 3` (Podufalov, 1975): an automorphism of order `3`, coprime to `|Sz(8)| = 29120`,
centralizing `C_G(τ)` for an element `τ` of order `5`. Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 4.23 (G. Glauberman); resolution: N. D. Podufalov,
letter of 3 September 1975, recorded in the Kourovka Archive, Kourovka Archive of Solved Problems,
Problem 4.23: Not always; for example, G = Sz(8), |τ| = 5, |α| = 3,
https://arxiv.org/abs/1401.0300v49.
-/
theorem coprimeAutomorphismCentralizingCentralizerTrivial_refuted :
    ¬ coprimeAutomorphismCentralizingCentralizerTrivial := by
  intro h
  apply alpha_ne
  apply h sz tau alpha simple_sz _ _ fixes_centralizer
  · rw [tau_order]
    decide
  · rw [alpha_order, card_sz]
    decide

end MathlibExt.GroupTheory.CoprimeAutomorphismCentralizerKourovka4Problem23Wanted
