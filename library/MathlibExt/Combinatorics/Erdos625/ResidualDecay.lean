/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.AlmostBlockLimit
public import MathlibExt.Combinatorics.Erdos625.Marking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology

private abbrev sig (r : Multiset ℕ) (f : ℕ → ℝ) := (r.map f).sum
private abbrev mass (r : Multiset ℕ) : ℝ := r.sum
private abbrev marks (l r : Multiset ℕ) :=
  ∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u)
private abbrev pairs (r : Multiset ℕ) := (r.map (fun u => u.choose 2)).sum
private noncomputable abbrev c := log 2 / 2
private noncomputable abbrev d := 2 / log 2
private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev energy (s k u : ℕ) : ℝ :=
  log k + u * log s - log u.factorial - u.choose 2 * log 2

private theorem sig_lin (r : Multiset ℕ) (b v : ℝ) (f : ℕ → ℝ) :
    sig r (fun u => u * b + f u * v) = mass r * b + sig r f * v := by
  induction r using Multiset.induction_on with
  | empty => simp [sig, mass]
  | cons u r ih => simp only [sig, Multiset.map_cons, Multiset.sum_cons, mass, Nat.cast_add] at ih ⊢
                   linarith only [ih, add_mul (u : ℝ) (r.sum : ℝ) b]

private theorem marks_pos (l r : Multiset ℕ) : 0 < marks l r :=
  prod_pos fun u _ => Nat.choose_pos (by rw [Multiset.count_add]; omega)

private theorem marks_bound (l r : Multiset ℕ) : marks l r ≤ (l + r).card ^ r.card := by
  let S := (l + r).toFinset
  have hpow (u : ℕ) : ((l + r).count u).choose (l.count u) ≤ (l + r).card ^ r.count u := by
    rw [Multiset.count_add, Nat.choose_symm_add]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by
      rw [← Multiset.count_add]; exact Multiset.count_le_card ..) _)
  have hsum : ∑ u ∈ S, r.count u = r.card :=
    Multiset.sum_count_eq_card fun _ h =>
      Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr h))
  calc
    _ ≤ ∏ u ∈ S, (l + r).card ^ r.count u := Finset.prod_le_prod fun u _ => hpow u
    _ = _ := by rw [prod_pow_eq_pow_sum, hsum]

private theorem energy_sum (r : Multiset ℕ) (s k : ℕ) :
    sig r (energy s k) = r.card * log k + mass r * log s -
      log ((r.map Nat.factorial).prod : ℕ) - pairs r * log 2 := by
  induction r using Multiset.induction_on with
  | empty => simp [pairs, sig, mass]
  | cons u r ih =>
    have hp : 0 < (r.map Nat.factorial).prod := Multiset.prod_pos (fun x hx => by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _)
    simp only [sig, energy, pairs, mass, Multiset.card_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.prod_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      log_mul (by positivity : (u.factorial : ℝ) ≠ 0) (by positivity :
        (((r.map Nat.factorial).prod : ℕ) : ℝ) ≠ 0)] at ih ⊢
    linarith only [ih, add_mul (u : ℝ) (r.sum : ℝ) (log s),
      add_mul (r.card : ℝ) 1 (log k), add_mul (u.choose 2 : ℝ) (pairs r : ℝ) (log 2)]

/-- **Marking cost for a residual profile.** Let $l,r$ be multisets of nonnegative block sizes,
$r$ nonempty with all sizes positive, $k=|l+r|$ the total number of classes and $s=\sum r$.
Let $B=\prod_u\binom{l_u+r_u}{l_u}$ and let $Y_r$ count unordered proper colorings of profile
$r$ on $s$ labeled vertices. Then $B\mathbb E Y_r>0$ and its logarithm is bounded by
$\sum_{u\in r}(\log k+u\log s-\log(u!)-\binom u2\log2)$, with repetitions counted.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The marked residual estimates in the independent-edge law are derived here. -/
public theorem marked_residual_log_upper (l r : Multiset ℕ) (hr : 0 ∉ r) (hs : 0 < r.sum) :
    let B := (∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u) : ℕ)
    let V := (B : ℝ) * profileMean r.sum r
    0 < V ∧ log V ≤ (r.map (fun u : ℕ => log (l + r).card + u * log r.sum -
      log u.factorial - u.choose 2 * log 2)).sum := by
  intro B V
  let s := r.sum
  let k := (l + r).card
  let I := (r.map Nat.factorial).prod
  let J := ∏ u ∈ r.toFinset, (r.count u).factorial
  have hi : 0 < I := Multiset.prod_pos (fun x hx => by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _)
  have hj : 0 < J := prod_pos fun _ _ => Nat.factorial_pos _
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (marks_pos l r)
  have hk : 0 < k := by
    have h : r ≠ 0 := by rintro rfl; simp at hs
    dsimp only [k]; rw [Multiset.card_add]; have hc := Multiset.card_pos.mpr h; omega
  have hm := mean_profile_count (univ : Finset (Fin s)) r hr (by simp [s])
  simp only [card_univ, Fintype.card_fin, s, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    mul_one, Nat.cast_mul] at hm
  change profileMean s r = s.factorial / ((I : ℝ) * J * 2 ^ pairs r) at hm
  have hpos : 0 < profileMean s r := hm.symm ▸ (by positivity)
  refine ⟨mul_pos hb hpos, ?_⟩
  change log ((B : ℝ) * profileMean s r) ≤ sig r (energy s k)
  rw [energy_sum, hm, log_mul hb.ne' (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  have hbl := log_le_log hb (show (B : ℝ) ≤ (k : ℝ)^r.card by exact_mod_cast marks_bound l r)
  have hsl := log_le_log (by positivity : (0 : ℝ) < s.factorial)
    (show (s.factorial : ℝ) ≤ (s : ℝ)^s by exact_mod_cast Nat.factorial_le_pow s)
  rw [log_pow] at hbl hsl
  change _ ≤ _ + (s : ℝ) * log s - log I - _
  linarith only [hbl, hsl, log_natCast_nonneg J]

private theorem block_scale : ∀ᶠ n : ℕ in atTop, 1 < n ∧ ∀ u : ℕ, aN n ≤ 2 * u →
    log n ≤ 2 * u ∧ log n - log u + 1 - c * ((aN n : ℝ) - 1) ≤ 4 := by
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  filter_upwards [hscale, eventually_ge_atTop 2] with n h hn
  refine ⟨hn, ?_⟩
  intro u hu
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hd : 2 ≤ d := (le_div_iff₀ h2).mpr (by linarith [log_two_lt_d9])
  have hc : 0 < c := half_pos h2
  have hex : c * d = 1 := by dsimp only [c,d]; field_simp
  have hx : 0 < log n := log_pos (by exact_mod_cast hn)
  have hlo : d / 2 * log n ≤ (aN n : ℝ) := h.2.2.2.1
  have hu' : (aN n : ℝ) ≤ 2 * u := by exact_mod_cast hu
  have hu0 : 0 < (u : ℝ) := by nlinarith only [hlo, hu', mul_le_mul_of_nonneg_right hd hx.le, hx]
  have hdu : 0 < d * log n := mul_pos (by linarith) hx
  have hratio := log_le_log hdu (show d * log n ≤ 4 * u by linarith only [hlo, hu'])
  rw [log_mul (by norm_num : (4 : ℝ) ≠ 0) hu0.ne'] at hratio
  have hf := Nat.lt_floor_add_one (alphaReal n)
  change d * (log n - log (d * log n) + 1) + 1 < (aN n : ℝ) + 1 at hf
  have hn' := mul_lt_mul_of_pos_left (lt_of_add_lt_add_right hf) hc
  rw [← mul_assoc, hex, one_mul] at hn'
  have h4 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  refine ⟨by nlinarith only [hlo, hu', mul_le_mul_of_nonneg_right hd hx.le], ?_⟩
  have hc' : c ≤ 1 := by dsimp only [c]; linarith [log_two_lt_d9]
  linarith only [hratio, hn', h4, hc']

private noncomputable abbrev atom (a u : ℕ) := (2 : ℝ) ^ (a - u)

private theorem one_energy {n s k a u : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hua : u ≤ a)
    (hcost : log n ≤ 2 * u ∧ log n - log u + 1 - c * (a - 1 : ℝ) ≤ 4)
    {T : ℝ} (hT : 0 < T) :
    energy s k u ≤ u * (6 + log s - log n + log T / 2 - 1 / 2) +
      (u * atom a u) * (1 / (2 * T)) := by
  have hlogk := log_le_log (Nat.cast_pos.mpr hk : 0 < (k : ℝ)) (Nat.cast_le.mpr hkn)
  have hb := (factorial_log_remainder u).1
  have hpos : 0 < atom a u := pow_pos (by norm_num) _
  have ht := log_le_sub_one_of_pos (div_pos hpos hT)
  rw [log_div hpos.ne' hT.ne', atom, log_pow, Nat.cast_sub hua] at ht
  dsimp only [energy]
  rw [Nat.cast_choose_two ℝ]
  have hTinv : (1 / (2 * T)) = T⁻¹ / 2 := by ring
  rw [hTinv]; rw [div_eq_mul_inv] at ht
  dsimp only [c] at hcost
  nlinarith only [hlogk, hcost.1, hb, mul_le_mul_of_nonneg_left hcost.2 (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg u)]

private theorem weighted_tail {a n s k : ℕ} {r : Multiset ℕ} (hs : s = r.sum) (hs0 : 0 < s)
    (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hua : ∀ u ∈ r, u ≤ a)
    (hc : ∀ u ∈ r, log n ≤ 2 * u ∧ log n - log u + 1 - c * (a - 1 : ℝ) ≤ 4)
    {H : ℝ} (hH : 0 < H) (hmom : sig r (fun u => u * atom a u) ≤ H * n) :
    sig r (energy s k) ≤ s * (6 + log H / 2 + log ((s : ℝ) / n) / 2) := by
  let T := H * n / s
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs0
  have hT : 0 < T := by dsimp [T]; positivity
  let v := 6 + log s - log n + log T / 2 - 1 / 2
  have h := Multiset.sum_map_le_sum_map (s := r) (energy s k)
    (fun u : ℕ => u * v + (u * atom a u) * (1 / (2 * T)))
    (fun u hu => one_energy hk hkn (hua u hu) (hc u hu) hT)
  change sig r (energy s k) ≤ sig r _ at h
  rw [sig_lin] at h
  have htop : H * n * (1 / (2 * T)) = s / 2 := by dsimp [T]; field_simp
  have h' := (mul_le_mul_of_nonneg_right hmom (by positivity : 0 ≤ 1 / (2 * T))).trans_eq htop
  have hlog : log T = log H + log n - log s := by
    dsimp only [T]; rw [log_div (mul_pos hH hn').ne' hs'.ne', log_mul hH.ne' hn'.ne']
  dsimp only [mass, v] at h
  rw [← hs, hlog] at h
  rw [log_div hs'.ne' hn'.ne']
  linarith only [h, h']

private theorem total_atoms (a j : ℕ) (y : ℕ → ℕ) :
    sig (sizesFromDeficits a j y) (atom a) = ∑ i ∈ Ico j a, (y i : ℝ) * 2 ^ i := by
  let f := (Multiset.sumAddMonoidHom (M := ℝ)).comp (Multiset.mapAddMonoidHom (atom a))
  change f (∑ i ∈ Ico j a, Multiset.replicate (y i) (a - i)) = _
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  change ((Multiset.replicate (y i) (a - i)).map (atom a)).sum = _
  simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, atom,
    Nat.sub_sub_self (mem_Ico.mp hi).2.le]

private theorem sub_atoms {l r : Multiset ℕ} {a : ℕ} (h : ∀ u ∈ r, u ≤ a) :
    sig r (fun u : ℕ => u * atom a u) ≤ a * sig (l + r) (atom a) := by
  have hh := Multiset.sum_map_le_sum_map (s := r) (fun u : ℕ => u * atom a u)
    (fun u : ℕ => (a : ℝ) * atom a u) (fun u hu =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h u hu)) (by dsimp only [atom]; positivity))
  rw [Multiset.sum_map_mul_left] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [sig, Multiset.map_add, Multiset.sum_add, le_add_iff_nonneg_left]
  apply Multiset.sum_nonneg
  intro x hx; obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; dsimp only [atom]; positivity

/-- **Exponential deficit budget for a complete block profile.** For a multiset $m$ of class
sizes put $a=\lfloor\alpha_0(n)\rfloor$. The conditions are $\sum m=n$, every size $u$ is positive
with $a/2\le u\le a$, and $\sum_{u\in m}2^{a-u}\le C|m|$, counting all multiplicities.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The formula above defines the version used here. -/
@[expose] public def hasDeficitBudget (n : ℕ) (m : Multiset ℕ) (C : ℝ) : Prop :=
  let a := ⌊alphaReal n⌋₊
  m.sum = n ∧ (∀ u ∈ m, 0 < u ∧ a ≤ 2 * u ∧ u ≤ a) ∧
    (m.map (fun u => (2 : ℝ) ^ (a - u))).sum ≤ C * m.card

private theorem class_bounds {n : ℕ} {m : Multiset ℕ} {C : ℝ} (h : hasDeficitBudget n m C) :
    m.card ≤ n ∧ aN n * m.card ≤ 2 * n := by
  obtain ⟨hs, hu, _⟩ := h
  have h1 := Multiset.card_nsmul_le_sum (s := m) (a := 1) fun u h => (hu u h).1
  have h2 := Multiset.sum_map_le_sum_map (s := m) (fun _ => aN n) (fun u => 2 * u)
    (fun u h => (hu u h).2.1)
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, hs] at h1
  have hl : (m.map (fun _ => aN n)).sum = aN n * m.card := by simp [mul_comm]
  have hr : (m.map (fun u => 2 * u)).sum = 2 * m.sum := by
    simpa only [Multiset.map_id'] using
      (Multiset.sum_map_mul_left (a := 2) (s := m) (f := fun u => u))
  rw [hl, hr, hs] at h2
  exact ⟨h1, h2⟩

/-- **Decay of the marked residual mean by vertex fraction.** Fix $C>0$. For all sufficiently
large $n$ suppose that the complete profile $l+r$ has exponential deficit budget $C$: sizes
lie in $[\lfloor\alpha_0(n)\rfloor/2,\lfloor\alpha_0(n)\rfloor]$ and their mean exponential
deficit is at most $C$. Put $s=\sum r>0$ and $B=\prod_u\binom{l_u+r_u}{l_u}$. If $Y_r$ counts
proper unordered colorings of profile $r$ on $s$ vertices, then
$\log(B\mathbb E Y_r)\le s(6+\tfrac12\log(2C)+\tfrac12\log(s/n))$. The same bound applies
to every residual subprofile, irrespective of how the common classes were chosen.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The marked residual estimates in the independent-edge law are derived here.
The exponential deficit is averaged over residual vertices rather than over classes. -/
public theorem marked_residual_log_decay {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop,
    ∀ l r : Multiset ℕ, hasDeficitBudget n (l + r) C → 0 < r.sum →
    let B := (∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u) : ℕ)
    log ((B : ℝ) * profileMean r.sum r) ≤ r.sum * (6 + log (2 * C) / 2 +
      log ((r.sum : ℝ) / n) / 2) := by
  filter_upwards [block_scale] with n hgeom
  intro l r h hs B
  have hclass := class_bounds h
  obtain ⟨hn, hup, htail⟩ := h
  have hmem (u : ℕ) (hu : u ∈ r) := hup u (Multiset.mem_add.mpr (Or.inr hu))
  have hr : 0 ∉ r := fun h0 => (hmem 0 h0).1.false
  have hk : 0 < (l + r).card := by
    have hne : r ≠ 0 := by rintro rfl; simp at hs
    rw [Multiset.card_add]; have hp := Multiset.card_pos.mpr hne; omega
  have hbudget : sig r (fun u => u * atom (aN n) u) ≤ (2 * C) * n := calc
    _ ≤ (aN n : ℝ) * sig (l + r) (atom (aN n)) := sub_atoms (fun u hu => (hmem u hu).2.2)
    _ ≤ (aN n : ℝ) * (C * (l + r).card) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (show (aN n : ℝ) * (l + r).card ≤
        2 * (n : ℝ) by exact_mod_cast hclass.2) hC.le]
  exact (marked_residual_log_upper l r hr hs).2.trans (weighted_tail rfl hs (by omega : 0 < n)
    hk hclass.1 (fun u hu => (hmem u hu).2.2) (fun u hu => hgeom.2 u (hmem u hu).2.1)
    (by positivity) hbudget)

/-- **Exponential suppression for small residual vertex fractions.** Fix a deficit budget $C>0$
and a desired rate $D>0$. There is a constant $0<\delta<1$ such that, for all large $n$, for
every profile $l+r$ of budget $C$ and every split with $0<s=\sum r\le\delta n$, the marking
multiplicity $B=\prod_u\binom{l_u+r_u}{l_u}$ times the ordinary profile mean on $s$ vertices
is at most $e^{-Ds}$. There is no lower cutoff on the positive residual volume.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The marked residual estimates in the independent-edge law are derived here. -/
public theorem marked_residual_exp_decay {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ l r : Multiset ℕ,
      hasDeficitBudget n (l + r) C → 0 < r.sum → (r.sum : ℝ) ≤ δ * n →
      (∏ u ∈ (l + r).toFinset, ((l + r).count u).choose (l.count u) : ℕ) *
        profileMean r.sum r ≤ exp (-D * r.sum) := by
  let K := 2 * (7 + |log (2 * C)| + D)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨exp (-K), exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos hK), ?_⟩
  filter_upwards [marked_residual_log_decay hC, eventually_ge_atTop 1] with n hh hn
  intro l r h hs hf
  have hr : 0 ∉ r := fun h0 => (h.2.1 0 (Multiset.mem_add.mpr (Or.inr h0))).1.false
  have hp := (marked_residual_log_upper l r hr hs).1
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsr : 0 < (r.sum : ℝ) := Nat.cast_pos.mpr hs
  have hlog := log_le_log (div_pos hsr hnr) ((div_le_iff₀ hnr).mpr hf)
  rw [log_exp] at hlog
  have hrate : 6 + log (2 * C) / 2 + log ((r.sum : ℝ) / n) / 2 ≤ -D := by
    dsimp only [K] at hlog; linarith only [hlog, le_abs_self (log (2 * C)), abs_nonneg (log (2*C))]
  rw [← log_le_log_iff hp (exp_pos _), log_exp]
  exact (hh l r h hs).trans ((mul_le_mul_of_nonneg_left hrate hsr.le).trans_eq (mul_comm ..))

/-- **Rounded profiles have a uniform deficit budget.** Fix a deficit cutoff $j\ge0$, a tilt
bound $R\in\mathbb R$ and $D>0$. For large $n$ put $a=\lfloor\alpha_0(n)\rfloor$,
$w=\lceil8\sqrt{\log n}\rceil$. Suppose there are $y_i$ classes of size $a-i$ for $j\le i<a$,
number $k$ and total volume $n$, supported on $j\le i\le w$. If $p_i\le D e^{Ri-(\log2)i^2/2}$
and $\sum_{j\le i<a}|y_i-kp_i|\le2(w-j+1)$, the profile has deficit budget bounded by a
constant independent of $n,k,p,y$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.2, Lemmas 3.3–3.6)][heckelPanagiotou2024],
for ordinary partial-profile means.
The marked residual estimates in the independent-edge law are derived here. -/
public theorem rounded_deficit_budget (j : ℕ) (R : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
      ∀ (k : ℕ) (y : ℕ → ℕ) (p : ℕ → ℝ), (∑ i ∈ Ico j a, y i) = k →
      (∑ i ∈ Ico j a, (a - i) * y i) = n →
      (∀ i, i ∉ Icc j (retainedWidth n) → y i = 0) →
      (∀ i ∈ Ico j a, p i ≤ D * exp (R * i - log 2 / 2 * (i : ℝ) ^ 2)) →
      (∑ i ∈ Ico j a, |(y i : ℝ) - k * p i|) ≤ 2 * (retainedWidth n - j + 1 : ℕ) →
      hasDeficitBudget n (sizesFromDeficits a j y) C := by
  obtain ⟨C, hC, hb⟩ := rounded_exponential_moment j R hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, retainedWidth_le_alpha] with n h hw
  intro a k y p hk hn hsup henv hd
  change 16 * retainedWidth n ≤ a at hw
  have hc : (sizesFromDeficits a j y).card = k := by
    simpa only [sizesFromDeficits, Multiset.card_sum, Multiset.card_replicate] using hk
  have hfit : n ≤ k * a := by
    rw [← hn, ← hk, sum_mul]
    exact sum_le_sum fun i _ => (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (mul_comm ..)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sizesFromDeficits, Multiset.sum_sum, Multiset.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, mul_comm] using hn
  · intro u hu
    obtain ⟨i, hi, hy⟩ := Multiset.mem_sum.mp hu
    have he := Multiset.eq_of_mem_replicate hy
    have hi' := (Finset.mem_Ico.mp hi).2
    have hne : y i ≠ 0 := fun hz => by simp [hz] at hy
    have hiw := (Finset.mem_Icc.mp (not_imp_comm.mp (hsup i) hne)).2
    change 0 < u ∧ a ≤ 2 * u ∧ u ≤ a
    omega
  · change sig (sizesFromDeficits a j y) (atom a) ≤ _
    rw [total_atoms, hc]
    exact h k hfit y p hsup henv hd

end SimpleGraph.BoundedColoring
