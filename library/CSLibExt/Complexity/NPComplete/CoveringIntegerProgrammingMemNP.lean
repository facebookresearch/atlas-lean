/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import Mathlib.Tactic.Positivity

/-!
# COVERING INTEGER PROGRAMMING belongs to NP

Every entry of `A`, `b`, `c`, and `x` is nonnegative, with `Aᵢⱼ, cⱼ ∈ [0, 1]` and `bᵢ ≥ 1`.
Clamping every entry of a feasible solution `x` to a bound `B` exceeding `bᵢ.1 * Aᵢⱼ.2` for all
rows and entries preserves `A x ≥ b` (any entry that gets clamped to `B` with `Aᵢⱼ > 0` covers
row `i` on its own) and cannot increase `c · x`.

To verify `Aᵢ · x ≥ bᵢ` and `c · x ≤ K` in pure binary natural arithmetic without division or
iterative rational accumulation, the certificate supplies `x` together with a positive integer
denominator `D`, a list of scaled term numerators `t`, and their pairing `v = x.zip t` for the cost
vector and for each constraint row. For each row the verifier checks `tⱼ * qⱼ ≤ D * pⱼ * xⱼ` and
`bᵢ.1 * D ≤ (∑ tⱼ) * bᵢ.2`; for the cost it checks `D * cⱼ.1 * xⱼ ≤ tⱼ * cⱼ.2` and
`∑ tⱼ ≤ K * D`. Taking `D = ∏ qⱼ` makes every inequality exact and keeps all bit lengths linear in
the raw input length.

The certificate and polynomial-time verifier are derived here for the decision problem defined in
`CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev DotCert := ℕ × List ℕ × List (ℕ × ℕ)
private abbrev Cert := List ℕ × DotCert × List DotCert

private def validDot (lower : Bool) (a : List (ℕ × ℕ)) (x : List ℕ) (dc : DotCert) : Prop :=
  0 < dc.1 ∧
    List.Forall₂ (fun xj pj => xj = pj.1) x dc.2.2 ∧
    List.Forall₂ (fun tj pj => tj = pj.2) dc.2.1 dc.2.2 ∧
    List.Forall₂ (fun aj pj =>
      if lower then pj.2 * aj.2 ≤ dc.1 * aj.1 * pj.1
      else dc.1 * aj.1 * pj.1 ≤ pj.2 * aj.2) a dc.2.2

private def validRow (x : List ℕ) (r : List (ℕ × ℕ) × (ℕ × ℕ)) (dc : DotCert) : Prop :=
  (∀ q ∈ r.1, InUnit q) ∧ 0 < r.2.2 ∧ r.2.2 ≤ r.2.1 ∧
    validDot true r.1 x dc ∧ r.2.1 * dc.1 ≤ dc.2.1.sum * r.2.2

private def valid (i : CoveringIntegerProgrammingInstance) (cert : Cert) : Prop :=
  0 < i.2.2.2 ∧ i.2.2.1.length = i.1 ∧ (∀ q ∈ i.2.2.1, InUnit q) ∧
    validDot false i.2.2.1 cert.1 cert.2.1 ∧ cert.2.1.2.1.sum ≤ i.2.2.2 * cert.2.1.1 ∧
    List.Forall₂ (validRow cert.1) i.2.1 cert.2.2

/-! ### Basic properties of `dot` -/

private theorem dot_nil_left (x : List ℕ) : dot [] x = 0 := by
  simp [dot]

private theorem dot_nil_right (a : List (ℕ × ℕ)) : dot a [] = 0 := by
  simp [dot]

private theorem dot_cons (q : ℕ × ℕ) (a : List (ℕ × ℕ)) (k : ℕ) (x : List ℕ) :
    dot (q :: a) (k :: x) = toRat q * (k : ℚ) + dot a x := by
  simp [dot]

private theorem dot_nonneg (a : List (ℕ × ℕ)) (x : List ℕ) : 0 ≤ dot a x := by
  induction a generalizing x with
  | nil => simp [dot_nil_left]
  | cons q a ih =>
    cases x with
    | nil => simp [dot_nil_right]
    | cons k x =>
      rw [dot_cons]
      have hq : (0 : ℚ) ≤ toRat q * (k : ℚ) := by unfold toRat; positivity
      exact add_nonneg hq (ih x)

private theorem term_le_dot {a : List (ℕ × ℕ)} {y : List ℕ} {q : ℕ × ℕ} {k : ℕ}
    (h : (q, k) ∈ a.zip y) : toRat q * (k : ℚ) ≤ dot a y := by
  induction a generalizing y with
  | nil => simp at h
  | cons r a ih =>
    cases y with
    | nil => simp at h
    | cons m y =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rw [dot_cons]
      rcases h with ⟨rfl, rfl⟩ | h'
      · linarith [dot_nonneg a y]
      · have hr : (0 : ℚ) ≤ toRat r * (m : ℚ) := by unfold toRat; positivity
        linarith [ih h']

/-! ### Soundness -/

private theorem validDot_lower {a : List (ℕ × ℕ)} {x : List ℕ} {dc : DotCert}
    (ha : ∀ q ∈ a, 0 < q.2) (h : validDot true a x dc) :
    (dc.2.1.sum : ℚ) / (dc.1 : ℚ) ≤ dot a x := by
  obtain ⟨D, t, v⟩ := dc
  dsimp only [validDot] at h
  obtain ⟨hD, hx, ht, hv⟩ := h
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  induction hv generalizing x t with
  | nil =>
    cases hx
    cases ht
    simp [dot_nil_left]
  | @cons q p as vs hqp _ ih =>
    cases hx with
    | cons hxp hx' =>
      cases ht with
      | cons htp ht' =>
        have hq2 : (0 : ℚ) < q.2 := by exact_mod_cast ha q List.mem_cons_self
        have hterm : (p.2 : ℚ) / D ≤ toRat q * (p.1 : ℚ) := by
          unfold toRat
          rw [div_le_iff₀ hD', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hq2]
          have hle : p.2 * q.2 ≤ D * q.1 * p.1 := by simpa using hqp
          have hle' : (p.2 : ℚ) * q.2 ≤ D * q.1 * p.1 := by exact_mod_cast hle
          linarith
        have htail := ih (fun r hr => ha r (List.mem_cons_of_mem q hr)) _ hx' ht'
        simp only [List.sum_cons, Nat.cast_add, add_div, dot_cons, hxp, htp]
        exact add_le_add hterm htail

private theorem validDot_upper {a : List (ℕ × ℕ)} {x : List ℕ} {dc : DotCert}
    (ha : ∀ q ∈ a, 0 < q.2) (h : validDot false a x dc) :
    dot a x ≤ (dc.2.1.sum : ℚ) / (dc.1 : ℚ) := by
  obtain ⟨D, t, v⟩ := dc
  dsimp only [validDot] at h
  obtain ⟨hD, hx, ht, hv⟩ := h
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  induction hv generalizing x t with
  | nil =>
    cases hx
    cases ht
    simp [dot_nil_left]
  | @cons q p as vs hqp _ ih =>
    cases hx with
    | cons hxp hx' =>
      cases ht with
      | cons htp ht' =>
        have hq2 : (0 : ℚ) < q.2 := by exact_mod_cast ha q List.mem_cons_self
        have hterm : toRat q * (p.1 : ℚ) ≤ (p.2 : ℚ) / D := by
          unfold toRat
          rw [le_div_iff₀ hD', div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq2]
          have hle : D * q.1 * p.1 ≤ p.2 * q.2 := by simpa using hqp
          have hle' : (D : ℚ) * q.1 * p.1 ≤ p.2 * q.2 := by exact_mod_cast hle
          linarith
        have htail := ih (fun r hr => ha r (List.mem_cons_of_mem q hr)) _ hx' ht'
        simp only [List.sum_cons, Nat.cast_add, add_div, dot_cons, hxp, htp]
        exact add_le_add hterm htail

private theorem valid_sound {i : CoveringIntegerProgrammingInstance} {cert : Cert}
    (h : valid i cert) : WellFormed i ∧ CoveringIntegerProgrammingFeasible i := by
  obtain ⟨n, rows, c, K⟩ := i
  obtain ⟨x, cc, rcs⟩ := cert
  dsimp only [valid] at h
  obtain ⟨hK, hclen, hcunit, hcdot, hcsum, hrows⟩ := h
  have hxlen : x.length = n := by
    rw [hcdot.2.1.length_eq, ← hcdot.2.2.2.length_eq, hclen]
  have hrow_ex : ∀ r ∈ rows, ∃ dc, validRow x r dc := by
    intro r hr
    clear hclen hcunit hcdot hcsum hxlen hK
    induction hrows with
    | nil => cases hr
    | cons hhd _ ih =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨_, hhd⟩
      · exact ih hr'
  refine ⟨⟨?_, hclen, hcunit, hK⟩, x, hxlen, ?_, ?_⟩
  · intro r hr
    obtain ⟨dc, hru, hb2, hb12, hdot, -⟩ := hrow_ex r hr
    exact ⟨by rw [hdot.2.2.2.length_eq, ← hdot.2.1.length_eq, hxlen], hru, hb2, hb12⟩
  · intro r hr
    obtain ⟨dc, hru, hb2, -, hdot, hsum⟩ := hrow_ex r hr
    have hlow := validDot_lower (fun q hq => (hru q hq).1) hdot
    have hD' : (0 : ℚ) < dc.1 := by exact_mod_cast hdot.1
    have hb2' : (0 : ℚ) < r.2.2 := by exact_mod_cast hb2
    have hrat : toRat r.2 ≤ (dc.2.1.sum : ℚ) / (dc.1 : ℚ) := by
      unfold toRat
      rw [div_le_div_iff₀ hb2' hD']
      exact_mod_cast hsum
    exact hrat.trans hlow
  · have hup := validDot_upper (fun q hq => (hcunit q hq).1) hcdot
    have hD' : (0 : ℚ) < cc.1 := by exact_mod_cast hcdot.1
    have hbound : (cc.2.1.sum : ℚ) / (cc.1 : ℚ) ≤ (K : ℚ) := by
      rw [div_le_iff₀ hD']
      exact_mod_cast hcsum
    exact hup.trans hbound

/-! ### Clamping a feasible solution -/

private theorem dot_mono_right {a : List (ℕ × ℕ)} {x y : List ℕ}
    (hxy : List.Forall₂ (· ≤ ·) x y) : dot a x ≤ dot a y := by
  induction hxy generalizing a with
  | nil => simp [dot_nil_right]
  | cons hk _ ih =>
    cases a with
    | nil => simp [dot_nil_left]
    | cons q a =>
      rw [dot_cons, dot_cons]
      have hq : (0 : ℚ) ≤ toRat q := by unfold toRat; positivity
      exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hq) (ih (a := a))

private theorem dot_clamp_row {a : List (ℕ × ℕ)} {b : ℕ × ℕ} {x : List ℕ} {B : ℕ}
    (ha : ∀ q ∈ a, 0 < q.2) (hb : 0 < b.2) (hB : ∀ q ∈ a, b.1 * q.2 ≤ B)
    (hdot : toRat b ≤ dot a x) : toRat b ≤ dot a (x.map fun m => min m B) := by
  by_cases hbig : ∃ p ∈ a.zip x, 0 < p.1.1 ∧ B ≤ p.2
  · obtain ⟨⟨q, k⟩, hmem, hq1, hkB⟩ := hbig
    dsimp only at hq1 hkB
    have hq_mem : q ∈ a := (List.of_mem_zip hmem).1
    have hq2 : (0 : ℚ) < q.2 := by exact_mod_cast ha q hq_mem
    have hb2 : (0 : ℚ) < b.2 := by exact_mod_cast hb
    have hterm_le : toRat b ≤ toRat q * ((min k B : ℕ) : ℚ) := by
      rw [Nat.min_eq_right hkB]
      unfold toRat
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hb2 hq2]
      have h1 : b.1 * q.2 ≤ B := hB q hq_mem
      have h2 : B ≤ q.1 * B * b.2 := by
        calc B = 1 * B * 1 := by ring
          _ ≤ q.1 * B * b.2 := Nat.mul_le_mul (Nat.mul_le_mul_right B hq1) hb
      exact_mod_cast h1.trans h2
    have hmem_map : (q, min k B) ∈ a.zip (x.map fun m => min m B) := by
      clear hdot hB ha hb hterm_le hq_mem hq2 hb2 hq1 hkB
      induction a generalizing x with
      | nil => simp at hmem
      | cons r a ih =>
        cases x with
        | nil => simp at hmem
        | cons m x =>
          simp only [List.zip_cons_cons, List.mem_cons, List.map_cons, Prod.mk.injEq] at hmem ⊢
          rcases hmem with ⟨rfl, rfl⟩ | h'
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (ih h')
    exact hterm_le.trans (term_le_dot hmem_map)
  · push Not at hbig
    have heq : dot a (x.map fun m => min m B) = dot a x := by
      clear hdot hB ha hb
      induction a generalizing x with
      | nil => simp [dot_nil_left]
      | cons q a ih =>
        cases x with
        | nil => simp [dot_nil_right]
        | cons k x =>
          simp only [List.map_cons, dot_cons]
          have hhead : toRat q * ((min k B : ℕ) : ℚ) = toRat q * (k : ℚ) := by
            by_cases hq1 : 0 < q.1
            · have hklt : k < B := hbig (q, k) (by simp) hq1
              rw [Nat.min_eq_left hklt.le]
            · have hq0 : q.1 = 0 := by omega
              simp [toRat, hq0]
          rw [hhead, ih (fun p hp => hbig p (List.mem_cons_of_mem _ hp))]
    rwa [heq]

/-! ### Constructing exact scaled dot-product certificates -/

private def mkDotCert (a : List (ℕ × ℕ)) (x : List ℕ) : DotCert :=
  let D := (a.map Prod.snd).prod
  let t := List.zipWith (fun q k => q.1 * k * (D / q.2)) a x
  (D, t, x.zip t)

private theorem mkDotCert_props {a : List (ℕ × ℕ)} {x : List ℕ}
    (ha : ∀ q ∈ a, InUnit q) (hlen : x.length = a.length) :
    let dc := mkDotCert a x
    (∀ lower, validDot lower a x dc) ∧
      (dc.2.1.sum : ℚ) / (dc.1 : ℚ) = dot a x ∧
      ∀ y ∈ dc.2.1, ∀ B, (∀ k ∈ x, k ≤ B) → y ≤ B * dc.1 := by
  let D := (a.map Prod.snd).prod
  let t := List.zipWith (fun q k => q.1 * k * (D / q.2)) a x
  have hD : 0 < D := List.prod_pos fun d hd => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact (ha q hq).1
  have hdvd : ∀ q ∈ a, q.2 ∣ D := fun q hq => List.dvd_prod (List.mem_map_of_mem hq)
  have htlen : t.length = x.length := by simp [t, hlen]
  have hfx : List.Forall₂ (fun xj pj => xj = pj.1) x (x.zip t) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [htlen], fun j hj _ => by simp⟩
  have hft : List.Forall₂ (fun tj pj => tj = pj.2) t (x.zip t) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [htlen], fun j hj _ => by simp⟩
  have hfa : List.Forall₂ (fun aj pj => pj.2 * aj.2 = D * aj.1 * pj.1) a (x.zip t) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [htlen, hlen], fun j hj _ => ?_⟩
    have hjx : j < x.length := hlen ▸ hj
    have hjt : j < t.length := htlen ▸ hjx
    simp only [List.get_eq_getElem, List.getElem_zip, t, List.getElem_zipWith]
    have hcancel : D / a[j].2 * a[j].2 = D := Nat.div_mul_cancel (hdvd a[j] (List.getElem_mem hj))
    calc a[j].1 * x[j] * (D / a[j].2) * a[j].2
        = a[j].1 * x[j] * (D / a[j].2 * a[j].2) := by ring
      _ = a[j].1 * x[j] * D := by rw [hcancel]
      _ = D * a[j].1 * x[j] := by ring
  have hsum : (t.sum : ℚ) / (D : ℚ) = dot a x := by
    have hD' : (D : ℚ) ≠ 0 := by positivity
    have hgen : ∀ (as : List (ℕ × ℕ)) (xs : List ℕ),
        (∀ q ∈ as, 0 < q.2 ∧ q.2 ∣ D) →
        ((List.zipWith (fun q k => q.1 * k * (D / q.2)) as xs).sum : ℚ) / (D : ℚ) = dot as xs := by
      intro as
      induction as with
      | nil => intro xs _; simp [dot_nil_left]
      | cons q as ih =>
        intro xs hq
        cases xs with
        | nil => simp [dot_nil_right]
        | cons k xs =>
          obtain ⟨hq2, hqdvd⟩ := hq q List.mem_cons_self
          have hq2' : (q.2 : ℚ) ≠ 0 := by positivity
          have hterm : ((q.1 * k * (D / q.2) : ℕ) : ℚ) / (D : ℚ) = toRat q * (k : ℚ) := by
            unfold toRat
            rw [div_mul_eq_mul_div, div_eq_div_iff hD' hq2']
            have hcancel : D / q.2 * q.2 = D := Nat.div_mul_cancel hqdvd
            have hnat : q.1 * k * (D / q.2) * q.2 = q.1 * k * D := by
              rw [Nat.mul_assoc, hcancel]
            exact_mod_cast hnat
          simp only [List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, add_div, dot_cons, hterm]
          rw [ih xs (fun r hr => hq r (List.mem_cons_of_mem q hr))]
    exact hgen a x fun q hq => ⟨(ha q hq).1, hdvd q hq⟩
  have hbound : ∀ y ∈ t, ∀ B, (∀ k ∈ x, k ≤ B) → y ≤ B * D := by
    intro y hy B hB
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hja : j < a.length := by simpa only [t, List.length_zipWith, hlen, Nat.min_self] using hj
    have hjx : j < x.length := hlen ▸ hja
    simp only [t, List.getElem_zipWith]
    have hq_mem : a[j] ∈ a := List.getElem_mem hja
    have hk_mem : x[j] ∈ x := List.getElem_mem hjx
    have hcancel : D / a[j].2 * a[j].2 = D := Nat.div_mul_cancel (hdvd a[j] hq_mem)
    calc a[j].1 * x[j] * (D / a[j].2)
        ≤ a[j].2 * B * (D / a[j].2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (ha a[j] hq_mem).2 (hB x[j] hk_mem))
      _ = B * (D / a[j].2 * a[j].2) := by ring
      _ = B * D := by rw [hcancel]
  refine ⟨fun lower => ?_, hsum, hbound⟩
  refine ⟨hD, hfx, hft, hfa.imp fun _ _ he => ?_⟩
  cases lower <;> simp [mkDotCert, D, he]

/-! ### Bit-length bounds from raw input decoding -/

private theorem decodeNat_size_le (b : List Bool) : (decodeNat b).size ≤ b.length + 1 := by
  simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] using
    Cslib.Complexity.FramedCNF.length_normalizeNat_le b

private theorem pair_sizes_le {b : List Bool} {q : ℕ × ℕ} (h : bitDecode b = some q) :
    q.1.size ≤ b.length ∧ q.2.size ≤ b.length := by
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts h
  have h1 := decodeNat_size_le u
  have h2 := decodeNat_size_le v
  rw [Option.some.inj hu] at h1
  rw [Option.some.inj hv] at h2
  simp only [List.length_append, length_delimit]
  omega

private theorem prod_snd_lt_pow (a : List (ℕ × ℕ)) :
    (a.map Prod.snd).prod < 2 ^ ((a.map fun q => q.2.size).sum + 1) := by
  induction a with
  | nil => decide
  | cons q a ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self q.2) ih

private def rowSize (r : List (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (r.1.map fun q => q.2.size).sum + r.2.1.size

private theorem list_encode_length_le {α : Type} [BitstringEncoding α] (xs : List α) (M : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp only [List.length_nil, Nat.zero_mul]; rfl
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem dotCert_encode_length_le (N : ℕ) (hN : 1 ≤ N) (dc : DotCert)
    (hD : dc.1.size ≤ N) (htlen : dc.2.1.length ≤ N) (hvlen : dc.2.2.length ≤ N)
    (ht : ∀ y ∈ dc.2.1, y.size ≤ 3 * N)
    (hv : ∀ p ∈ dc.2.2, p.1.size ≤ 3 * N ∧ p.2.size ≤ 3 * N) :
    (bitEncode dc).length ≤ 40 * N ^ 2 := by
  have htl := (list_nat_encode_length_le dc.2.1 (3 * N) ht).trans (Nat.mul_le_mul_right _ htlen)
  have hvl := (list_encode_length_le dc.2.2 (9 * N + 1) fun p hp => by
    obtain ⟨h1, h2⟩ := hv p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega).trans (Nat.mul_le_mul_right _ hvlen)
  change (delimit (bitEncode dc.1) ++ (delimit (bitEncode dc.2.1) ++ bitEncode dc.2.2)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {s : List Bool} {i : CoveringIntegerProgrammingInstance}
    (hs : bitDecode s = some i) (hw : WellFormed i)
    (hf : CoveringIntegerProgrammingFeasible i) :
    ∃ cert : Cert, valid i cert ∧ (bitEncode cert).length ≤ 180 * (s.length + 1) ^ 3 := by
  obtain ⟨n, rows, c, K⟩ := i
  dsimp only [WellFormed, CoveringIntegerProgrammingFeasible] at hw hf
  obtain ⟨hrows_wf, hclen, hcunit, hK⟩ := hw
  obtain ⟨x₀, hx₀len, hx₀rows, hx₀cost⟩ := hf
  obtain ⟨pn, rest1, rfl, -, hrest1⟩ := decoded_pair_parts hs
  obtain ⟨prows, rest2, rfl, hprows, hrest2⟩ := decoded_pair_parts hrest1
  obtain ⟨pc, pK, rfl, hpc, -⟩ := decoded_pair_parts hrest2
  set L := (delimit pn ++ (delimit prows ++ (delimit pc ++ pK))).length
  set N := L + 1
  have hN : 1 ≤ N := by omega
  have hprows_le : prows.length ≤ L := by
    simp only [L, List.length_append, length_delimit]; omega
  have hpc_le : pc.length ≤ L := by
    simp only [L, List.length_append, length_delimit]; omega
  have hrows_len : rows.length ≤ N := (decoded_list_length_le hprows).trans (by omega)
  have hn_le : n ≤ N := by
    rw [← hclen]
    exact (decoded_list_length_le hpc).trans (by omega)
  have hrow_sizes : ∀ r ∈ rows, rowSize r ≤ L := by
    have hsum : (rows.map rowSize).sum ≤ prows.length := by
      refine sum_le_of_decode rowSize (fun b r hbr => ?_) hprows
      obtain ⟨pa, pb, rfl, hpa, hpb⟩ := decoded_pair_parts hbr
      have ha_sum : (r.1.map fun q => q.2.size).sum ≤ pa.length :=
        sum_le_of_decode (fun q : ℕ × ℕ => q.2.size) (fun _ _ h => (pair_sizes_le h).2) hpa
      have hb_sz : r.2.1.size ≤ pb.length := (pair_sizes_le hpb).1
      simp only [rowSize, List.length_append, length_delimit]
      omega
    intro r hr
    exact (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans (hsum.trans hprows_le)
  have hc_sum : (c.map fun q => q.2.size).sum ≤ L :=
    (sum_le_of_decode (fun q : ℕ × ℕ => q.2.size) (fun _ _ h => (pair_sizes_le h).2) hpc).trans
      hpc_le
  set B := 2 ^ (2 * N)
  set x := x₀.map fun m => min m B
  have hxlen : x.length = n := by simp [x, hx₀len]
  have hxB : ∀ k ∈ x, k ≤ B := by
    intro k hk
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hk
    exact Nat.min_le_right m B
  have hx_size : ∀ k ∈ x, k.size ≤ 3 * N := by
    intro k hk
    rw [Nat.size_le]
    exact (hxB k hk).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hxcost : dot c x ≤ (K : ℚ) := by
    have hle : List.Forall₂ (· ≤ ·) x x₀ :=
      List.forall₂_iff_get.mpr ⟨by simp [x], fun j hj _ => by simp [x]⟩
    exact (dot_mono_right hle).trans hx₀cost
  have hxrows : ∀ r ∈ rows, toRat r.2 ≤ dot r.1 x := by
    intro r hr
    obtain ⟨-, hru, hb2, -⟩ := hrows_wf r hr
    have hrsz := hrow_sizes r hr
    refine dot_clamp_row (fun q hq => (hru q hq).1) hb2 (fun q hq => ?_) (hx₀rows r hr)
    have hqsz : q.2.size ≤ (r.1.map fun p => p.2.size).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hq)
    have hb1_lt : r.2.1 < 2 ^ N :=
      (Nat.lt_size_self r.2.1).trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold rowSize at hrsz; omega))
    have hq2_lt : q.2 < 2 ^ N :=
      (Nat.lt_size_self q.2).trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold rowSize at hrsz; omega))
    calc r.2.1 * q.2 ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hb1_lt.le hq2_lt.le
      _ = B := by simp only [B, two_mul, pow_add]
  let cc := mkDotCert c x
  let rcs := rows.map fun r => mkDotCert r.1 x
  have hcc_props := mkDotCert_props hcunit (by rw [hxlen, hclen])
  have hcc_D_lt : cc.1 < 2 ^ N :=
    (prod_snd_lt_pow c).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hcc_valid : validDot false c x cc := hcc_props.1 false
  have hcc_sum : cc.2.1.sum ≤ K * cc.1 := by
    have hD' : (0 : ℚ) < cc.1 := by exact_mod_cast hcc_valid.1
    have hq : (cc.2.1.sum : ℚ) / (cc.1 : ℚ) ≤ (K : ℚ) := hcc_props.2.1.symm ▸ hxcost
    exact_mod_cast (div_le_iff₀ hD').mp hq
  have hrcs_valid : List.Forall₂ (validRow x) rows rcs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [rcs], fun j hj _ => ?_⟩
    simp only [List.get_eq_getElem, rcs, List.getElem_map]
    have hrmem : rows[j] ∈ rows := List.getElem_mem hj
    obtain ⟨hrlen, hru, hb2, hb12⟩ := hrows_wf rows[j] hrmem
    have hrp := mkDotCert_props hru (by rw [hxlen, hrlen])
    have hrd := hrp.1 true
    have hD' : (0 : ℚ) < (mkDotCert rows[j].1 x).1 := by exact_mod_cast hrd.1
    have hb2' : (0 : ℚ) < rows[j].2.2 := by exact_mod_cast hb2
    have hle : toRat rows[j].2 ≤ ((mkDotCert rows[j].1 x).2.1.sum : ℚ) /
        ((mkDotCert rows[j].1 x).1 : ℚ) := hrp.2.1.symm ▸ hxrows rows[j] hrmem
    unfold toRat at hle
    exact ⟨hru, hb2, hb12, hrd, by exact_mod_cast (div_le_div_iff₀ hb2' hD').mp hle⟩
  have hdc_enc : ∀ (a : List (ℕ × ℕ)), (∀ q ∈ a, InUnit q) → a.length = n →
      (a.map Prod.snd).prod < 2 ^ N → (bitEncode (mkDotCert a x)).length ≤ 40 * N ^ 2 := by
    intro a ha hal hDlt
    have hp := mkDotCert_props ha (by rw [hxlen, hal])
    have hts : ∀ y ∈ (mkDotCert a x).2.1, y.size ≤ 3 * N := by
      intro y hy
      rw [Nat.size_le, show 3 * N = 2 * N + N by omega, pow_add]
      exact (hp.2.2 y hy B hxB).trans_lt (Nat.mul_lt_mul_of_pos_left hDlt (by positivity))
    refine dotCert_encode_length_le N hN (mkDotCert a x) (Nat.size_le.mpr hDlt)
      (by simp [mkDotCert, hxlen, hal, hn_le])
      (by simp [mkDotCert, hxlen, hal, hn_le]) hts ?_
    intro p hpv
    have hmem := List.of_mem_zip hpv
    exact ⟨hx_size p.1 hmem.1, hts p.2 hmem.2⟩
  have hx_enc : (bitEncode x).length ≤ 7 * N ^ 2 := by
    have h1 := list_nat_encode_length_le x (3 * N) hx_size
    rw [hxlen] at h1
    nlinarith
  have hcc_enc : (bitEncode cc).length ≤ 40 * N ^ 2 := hdc_enc c hcunit hclen hcc_D_lt
  have hrcs_enc : (bitEncode rcs).length ≤ 81 * N ^ 3 := by
    have h1 := list_encode_length_le rcs (40 * N ^ 2) (by
      intro dc hdc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hdc
      obtain ⟨hrlen, hru, -, -⟩ := hrows_wf r hr
      have hrsz := hrow_sizes r hr
      exact hdc_enc r.1 hru hrlen ((prod_snd_lt_pow r.1).trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold rowSize at hrsz; omega))))
    have hlen_rcs : rcs.length ≤ N := by simpa [rcs] using hrows_len
    nlinarith [Nat.mul_le_mul_right (2 * (40 * N ^ 2) + 1) hlen_rcs]
  refine ⟨(x, cc, rcs), ⟨hK, hclen, hcunit, hcc_valid, hcc_sum, hrcs_valid⟩, ?_⟩
  change (delimit (bitEncode x) ++ (delimit (bitEncode cc) ++ bitEncode rcs)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit]
  nlinarith

/-! ### The raw verifier and polynomial-time bound -/

private def listSumBits (b : List Bool) : List Bool :=
  firstFrame (Partition.reduceToSubsetSum b)

private theorem polyListSum : IsPolyTime listSumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem listSumBits_decode {b : List Bool} {ts : List ℕ}
    (hb : bitDecode (α := List ℕ) b = some ts) :
    decodeNat (listSumBits b) = ts.sum := by
  simp [listSumBits, Partition.reduceToSubsetSum, hb, Cslib.Complexity.Karp.encodeSS]

private def unitRaw (_ q : List Bool) : Bool :=
  decide (0 < decodeNat (afterFrame q)) &&
    !decide (decodeNat (afterFrame q) < decodeNat (firstFrame q))

private theorem polyUnitRaw : IsPolyTime fun s => unitRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and
    (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame))
    (polyNotB (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))

private theorem unitRaw_decode {c b : List Bool} {q : ℕ × ℕ}
    (hq : bitDecode (α := ℕ × ℕ) b = some q) :
    unitRaw c b = decide (0 < q.2 ∧ q.1 ≤ q.2) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hq
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [unitRaw, Option.some.inj h1, Option.some.inj h2]

private def dotTermRaw (lower : Bool) (D a p : List Bool) : Bool :=
  let lhs := decodeNat (afterFrame p) * decodeNat (afterFrame a)
  let rhs := decodeNat D * decodeNat (firstFrame a) * decodeNat (firstFrame p)
  if lower then decide (lhs ≤ rhs) else decide (rhs ≤ lhs)

private theorem polyDotTermRaw (lower : Bool) :
    IsPolyTime fun s =>
      dotTermRaw lower (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hD := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hp := polyAfterFrame.comp polyAfterFrame
  have hDa := polyEncodeMul hD (ha.comp polyFirstFrame)
  cases lower
  · have h := polyNatMulLe hDa (hp.comp polyFirstFrame)
      (hp.comp polyAfterFrame) (ha.comp polyAfterFrame)
    simpa only [dotTermRaw, Bool.false_eq_true, ↓reduceIte, decode_encodeNat,
      Function.comp_apply] using h
  · have h := polyNatMulLe (hp.comp polyAfterFrame) (ha.comp polyAfterFrame)
      hDa (hp.comp polyFirstFrame)
    simpa only [dotTermRaw, ↓reduceIte, decode_encodeNat, Function.comp_apply] using h

private def dotCheckRaw (lower : Bool) (x a dc : List Bool) : Bool :=
  let D := firstFrame dc
  let t := firstFrame (afterFrame dc)
  let v := afterFrame (afterFrame dc)
  decide (0 < decodeNat D) &&
    all2 (fun _ xj pj => decide (decodeNat xj = decodeNat (firstFrame pj))) [] x v &&
    all2 (fun _ tj pj => decide (decodeNat tj = decodeNat (afterFrame pj))) [] t v &&
    all2 (dotTermRaw lower) D a v

private theorem polyDotCheckRaw (lower : Bool) :
    IsPolyTime fun s =>
      dotCheckRaw lower (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hx := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hdc := polyAfterFrame.comp polyAfterFrame
  have hD := hdc.comp polyFirstFrame
  have ht := (hdc.comp polyAfterFrame).comp polyFirstFrame
  have hv := (hdc.comp polyAfterFrame).comp polyAfterFrame
  have hpos := polyNatLt (polyConst []) hD
  have hfst : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) =
        decodeNat (firstFrame (afterFrame (afterFrame s)))) :=
    polyNatEq (polyAfterFrame.comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hsnd : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) =
        decodeNat (afterFrame (afterFrame (afterFrame s)))) :=
    polyNatEq (polyAfterFrame.comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and hpos (polyAll2 hfst (polyConst []) hx hv))
      (polyAll2 hsnd (polyConst []) ht hv))
    (polyAll2 (polyDotTermRaw lower) hD ha hv)

private theorem dotCheckRaw_iff {lower : Bool} {xb ab dcb : List Bool}
    {x : List ℕ} {a : List (ℕ × ℕ)} {dc : DotCert}
    (hx : bitDecode xb = some x) (ha : bitDecode ab = some a) (hdc : bitDecode dcb = some dc) :
    dotCheckRaw lower xb ab dcb = true ↔ validDot lower a x dc := by
  obtain ⟨D, t, v⟩ := dc
  obtain ⟨hD, htv⟩ := decode_pair_fields hdc
  obtain ⟨ht, hv⟩ := decode_pair_fields htv
  have hD' : decodeNat (firstFrame dcb) = D := Option.some.inj hD
  have h1 : all2 (fun _ xj pj => decide (decodeNat xj = decodeNat (firstFrame pj))) [] xb
      (afterFrame (afterFrame dcb)) =
      (decide (x.length = v.length) && (x.zip v).all fun p => decide (p.1 = p.2.1)) := by
    refine all2_decode (Q := fun k (p : ℕ × ℕ) => decide (k = p.1)) hx hv fun b1 b2 k p hk hp => ?_
    obtain ⟨hp1, -⟩ := decode_pair_fields hp
    simp [Option.some.inj hk, Option.some.inj hp1]
  have h2 : all2 (fun _ tj pj => decide (decodeNat tj = decodeNat (afterFrame pj))) []
      (firstFrame (afterFrame dcb)) (afterFrame (afterFrame dcb)) =
      (decide (t.length = v.length) && (t.zip v).all fun p => decide (p.1 = p.2.2)) := by
    refine all2_decode (Q := fun k (p : ℕ × ℕ) => decide (k = p.2)) ht hv fun b1 b2 k p hk hp => ?_
    obtain ⟨-, hp2⟩ := decode_pair_fields hp
    simp [Option.some.inj hk, Option.some.inj hp2]
  have h3 : all2 (dotTermRaw lower) (firstFrame dcb) ab (afterFrame (afterFrame dcb)) =
      (decide (a.length = v.length) && (a.zip v).all fun p =>
        decide (if lower then p.2.2 * p.1.2 ≤ D * p.1.1 * p.2.1
          else D * p.1.1 * p.2.1 ≤ p.2.2 * p.1.2)) := by
    refine all2_decode (Q := fun (q p : ℕ × ℕ) =>
      decide (if lower then p.2 * q.2 ≤ D * q.1 * p.1
        else D * q.1 * p.1 ≤ p.2 * q.2)) ha hv fun b1 b2 q p hq hp => ?_
    obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
    obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
    cases lower <;> simp [dotTermRaw, hD', Option.some.inj hq1, Option.some.inj hq2,
      Option.some.inj hp1, Option.some.inj hp2]
  simp only [dotCheckRaw, hD', h1, h2, h3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    validDot, List.forall₂_iff_zip]
  constructor
  · rintro ⟨⟨⟨hDpos, hxlen, hxv⟩, htlen, htv'⟩, halen, hav⟩
    exact ⟨hDpos, ⟨hxlen, fun {k} {p} h => hxv (k, p) h⟩,
      ⟨htlen, fun {k} {p} h => htv' (k, p) h⟩, ⟨halen, fun {q} {p} h => hav (q, p) h⟩⟩
  · rintro ⟨hDpos, ⟨hxlen, hxv⟩, ⟨htlen, htv'⟩, ⟨halen, hav⟩⟩
    exact ⟨⟨⟨hDpos, hxlen, fun p h => hxv h⟩, htlen, fun p h => htv' h⟩,
      halen, fun p h => hav h⟩

private def rowCheckRaw (x r dc : List Bool) : Bool :=
  let a := firstFrame r
  let b := afterFrame r
  let D := firstFrame dc
  let t := firstFrame (afterFrame dc)
  allF unitRaw [] a &&
    decide (0 < decodeNat (afterFrame b)) &&
    !decide (decodeNat (firstFrame b) < decodeNat (afterFrame b)) &&
    dotCheckRaw true x a dc &&
    decide (decodeNat (firstFrame b) * decodeNat D ≤
      decodeNat (listSumBits t) * decodeNat (afterFrame b))

private theorem polyRowCheckRaw :
    IsPolyTime fun s =>
      rowCheckRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hx := polyFirstFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hdc := polyAfterFrame.comp polyAfterFrame
  have ha := hr.comp polyFirstFrame
  have hb := hr.comp polyAfterFrame
  have hD := hdc.comp polyFirstFrame
  have ht := (hdc.comp polyAfterFrame).comp polyFirstFrame
  have hdot : IsPolyTime fun s =>
      dotCheckRaw true (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
        (afterFrame (afterFrame s)) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hx (polyPack ha hdc)).comp (polyDotCheckRaw true)
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyAllF polyUnitRaw (polyConst []) ha)
          (polyNatLt (polyConst []) (hb.comp polyAfterFrame)))
        (polyNotB (polyNatLt (hb.comp polyFirstFrame) (hb.comp polyAfterFrame))))
      hdot)
    (polyNatMulLe (hb.comp polyFirstFrame) hD (ht.comp polyListSum) (hb.comp polyAfterFrame))

private theorem rowCheckRaw_iff {xb rb dcb : List Bool}
    {x : List ℕ} {r : List (ℕ × ℕ) × (ℕ × ℕ)} {dc : DotCert}
    (hx : bitDecode xb = some x) (hr : bitDecode rb = some r) (hdc : bitDecode dcb = some dc) :
    rowCheckRaw xb rb dcb = true ↔ validRow x r dc := by
  obtain ⟨a, b⟩ := r
  obtain ⟨D, t, v⟩ := dc
  obtain ⟨ha, hb⟩ := decode_pair_fields hr
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  obtain ⟨hD, htv⟩ := decode_pair_fields hdc
  obtain ⟨ht, -⟩ := decode_pair_fields htv
  have hu : allF unitRaw [] (firstFrame rb) = a.all (fun q => decide (0 < q.2 ∧ q.1 ≤ q.2)) :=
    allF_decode ha fun _ _ hq => unitRaw_decode hq
  simp only [rowCheckRaw, hu, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, dotCheckRaw_iff hx ha hdc,
    listSumBits_decode ht, Option.some.inj hb1, Option.some.inj hb2, Option.some.inj hD,
    validRow, InUnit, and_assoc]

private def verify (q : List Bool × List Bool) : Bool :=
  let nb := firstFrame q.1
  let rowsb := firstFrame (afterFrame q.1)
  let cb := firstFrame (afterFrame (afterFrame q.1))
  let Kb := afterFrame (afterFrame (afterFrame q.1))
  let xb := firstFrame q.2
  let ccb := firstFrame (afterFrame q.2)
  let rcsb := afterFrame (afterFrame q.2)
  let Dcb := firstFrame ccb
  let ub := firstFrame (afterFrame ccb)
  (bitDecode (α := CoveringIntegerProgrammingInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome &&
    decide (0 < decodeNat Kb) &&
    frameCountEq nb cb &&
    allF unitRaw [] cb &&
    dotCheckRaw false xb cb ccb &&
    decide (decodeNat (listSumBits ub) * 1 ≤ decodeNat Kb * decodeNat Dcb) &&
    all2 rowCheckRaw xb rowsb rcsb

private theorem polyVerify : IsPolyTime verify := by
  have hunf : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hi := polyFirstFrame.comp hunf
  have hw := polyAfterFrame.comp hunf
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hlnat := polyDecodable_list polyDecodable_nat
  have hlpair := polyDecodable_list hpair
  have hrow_dec := polyDecodable_prod hlpair hpair
  have hinst_dec : PolyDecodable CoveringIntegerProgrammingInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hrow_dec)
        (polyDecodable_prod hlpair polyDecodable_nat))
  have hdc_dec : PolyDecodable DotCert :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hlnat hlpair)
  have hcert_dec : PolyDecodable Cert :=
    polyDecodable_prod hlnat (polyDecodable_prod hdc_dec (polyDecodable_list hdc_dec))
  have hn := hi.comp polyFirstFrame
  have hrows := (hi.comp polyAfterFrame).comp polyFirstFrame
  have hc := ((hi.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hK := ((hi.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hx := hw.comp polyFirstFrame
  have hcc := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hrcs := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hDc := hcc.comp polyFirstFrame
  have hu := (hcc.comp polyAfterFrame).comp polyFirstFrame
  have hcdot := (polyPack hx (polyPack hc hcc)).comp (polyDotCheckRaw false)
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hcdot
  have h1 := combine Bool.and (hinst_dec _ hi) (hcert_dec _ hw)
  have h2 := combine Bool.and (combine Bool.and h1 (polyNatLt (polyConst []) hK))
    (polyFrameCountEq hn hc)
  have h3 := combine Bool.and (combine Bool.and h2 (polyAllF polyUnitRaw (polyConst []) hc)) hcdot
  have h4 := combine Bool.and h3 (polyNatMulLe (hu.comp polyListSum) (polyConst [true]) hK hDc)
  have hall := combine Bool.and h4 (polyAll2 polyRowCheckRaw hx hrows hrcs)
  refine polyFromRaw hall fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]
  rfl

private theorem verify_iff {s w : List Bool} {i : CoveringIntegerProgrammingInstance} {cert : Cert}
    (hs : bitDecode s = some i) (hw : bitDecode w = some cert) :
    verify (s, w) = true ↔ valid i cert := by
  classical
  obtain ⟨n, rows, c, K⟩ := i
  obtain ⟨x, cc, rcs⟩ := cert
  obtain ⟨hn, hr1⟩ := decode_pair_fields hs
  obtain ⟨hrows, hr2⟩ := decode_pair_fields hr1
  obtain ⟨hc, hK⟩ := decode_pair_fields hr2
  obtain ⟨hx, hcw⟩ := decode_pair_fields hw
  obtain ⟨hcc, hrcs⟩ := decode_pair_fields hcw
  obtain ⟨hDc, hcc2⟩ := decode_pair_fields hcc
  obtain ⟨hu, -⟩ := decode_pair_fields hcc2
  have hunit : allF unitRaw [] (firstFrame (afterFrame (afterFrame s))) =
      c.all (fun q => decide (0 < q.2 ∧ q.1 ≤ q.2)) :=
    allF_decode hc fun _ _ hq => unitRaw_decode hq
  have hrow_all : all2 rowCheckRaw (firstFrame w) (firstFrame (afterFrame s))
      (afterFrame (afterFrame w)) =
      (decide (rows.length = rcs.length) &&
        (rows.zip rcs).all fun p => decide (validRow x p.1 p.2)) := by
    refine all2_decode (Q := fun r dc => decide (validRow x r dc)) hrows hrcs fun rb dcb r dc hr
        hdc => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, rowCheckRaw_iff hx hr hdc]
  simp only [verify, hs, hw, Option.isSome_some, Bool.true_and, frameCountEq_decode hc, hunit,
    dotCheckRaw_iff hx hc hcc, listSumBits_decode hu, hrow_all, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, mul_one, Option.some.inj hn, Option.some.inj hK,
    Option.some.inj hDc, valid, InUnit, List.forall₂_iff_zip]
  constructor
  · rintro ⟨⟨⟨⟨⟨hKpos, hclen⟩, hcunit⟩, hcdot⟩, hcsum⟩, hrlen, hrz⟩
    exact ⟨hKpos, hclen, hcunit, hcdot, hcsum, hrlen, fun {r} {dc} h => hrz (r, dc) h⟩
  · rintro ⟨hKpos, hclen, hcunit, hcdot, hcsum, hrlen, hrz⟩
    exact ⟨⟨⟨⟨⟨hKpos, hclen⟩, hcunit⟩, hcdot⟩, hcsum⟩, hrlen, fun p h => hrz h⟩

/-- **COVERING INTEGER PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem coveringIntegerProgramming_mem_NP :
    coveringIntegerProgrammingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 180 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun s => ?_⟩
  cases hs : bitDecode (α := CoveringIntegerProgrammingInstance) s with
  | none => simp [coveringIntegerProgrammingDec, hs, verify]
  | some i =>
    simp only [coveringIntegerProgrammingDec, hs, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cert, hvalid, hlen⟩ := complete hs hw hf
      exact ⟨bitEncode cert, by simpa using hlen,
        (verify_iff hs (bitDecode_bitEncode cert)).mpr hvalid⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some cert => exact valid_sound ((verify_iff hs hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming
