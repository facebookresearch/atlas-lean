/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.RotationMap
import MathlibExt.Analysis.Fourier.ZModAddCharSum
import Mathlib.Tactic

/-!
# Fourier transport of the five-port walk on the discrete torus

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104.
The book gives the five directed steps and states a constant expansion result. Here the port,
reversal and Fourier transport calculations are verified, not a uniform lower bound on the
expansion. -/

@[expose] public section

namespace Combinatorics.TorusWalk

open Finset Complex
variable {M : ℕ}

/-- **The square torus of modulus $M$.**
Both vertices and frequencies are ordered pairs of residue classes. Fourier statements
require $M>0$ and do not require the modulus to be prime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, p. 103; this type is the construction's vertex set, also used to index its characters here. -/
abbrev Torus (M : ℕ) := ZMod M × ZMod M

/-- **Five labeled permutations of the torus.**
In label order the moves are stay, add one horizontally, add one vertically, shear the
second coordinate by the first, and rotate by a quarter turn. Each inverse permutation
retraces its own label; coincident destinations still count as separate ports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; this is the listed edge rule with its inverses bundled here as permutations. -/
def port (M : ℕ) : Fin 5 → Equiv.Perm (Torus M) :=
  ![Equiv.refl _,
    ⟨fun (x, y) ↦ (x + 1, y), fun (x, y) ↦ (x - 1, y), by intro p; simp, by intro p; simp⟩,
    ⟨fun (x, y) ↦ (x, y + 1), fun (x, y) ↦ (x, y - 1), by intro p; simp, by intro p; simp⟩,
    ⟨fun (x, y) ↦ (x, x + y), fun (x, y) ↦ (x, y - x), by rintro ⟨x, y⟩; simp,
      by rintro ⟨x, y⟩; simp⟩,
    ⟨fun (x, y) ↦ (-y, x), fun (x, y) ↦ (y, -x), by rintro ⟨x, y⟩; simp,
      by rintro ⟨x, y⟩; simp⟩]

/-- **Normalized directed or reversed step.**
For false average the endpoint values over the five forward labels. For true average over
the inverse permutations. The operator acts on observables: as a matrix its rows are indexed
by source vertices, with entries the arc counts divided by five (`walk_eq_count`), so a
probability mass on the vertices advances by its transpose. Adding reverse copies gives the
mean of the two operators, not an identification of opposite labels in the original digraph.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, p. 104;
the text notes reversal makes an undirected graph. The two averaging operators are specified
separately here. -/
noncomputable def walk (rev : Bool) (f : Torus M → ℂ) (v : Torus M) : ℂ :=
  (∑ i, f ((if rev then (port M i).symm else port M i) v)) / 5

private lemma reindex [NeZero M] (e : Equiv.Perm (Torus M)) (g f : Torus M → ℂ) :
    (∑ x, g x * f (e x)) = ∑ y, g (e.symm y) * f y := by
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e (fun y ↦ g (e.symm y) * f y)

private lemma transfer [NeZero M] (r : Bool) (g f : Torus M → ℂ) :
    (∑ x, g x * walk r f x) = ∑ y, walk (!r) g y * f y := by
  simp only [walk, ← mul_div_assoc, div_mul_eq_mul_div, mul_sum, sum_mul, ← sum_div]
  rw [sum_comm, sum_comm (s := (univ : Finset (Torus M))) (f := fun y i ↦
    g ((if !r then (port M i).symm else port M i) y) * f y)]
  congr 1; apply sum_congr rfl; intro i _; cases r <;> exact reindex _ g f

/-- **Reversal is the adjoint and the uniform law is stationary.**
For positive modulus, transport of the first observable across the uniform pairing applies
the reversed walk. In particular taking that observable constant preserves the vertex sum.
Both conclusions respect the multiplicities even for small moduli.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, p. 104;
regularity is stated in the book. This adjoint identity follows here from the individual port
permutations. -/
theorem reversal [NeZero M] (r : Bool) (g f : Torus M → ℂ) :
    (∑ x, star (g x) * walk r f x) = (∑ y, star (walk (!r) g y) * f y) ∧
    (∑ x, walk r f x) = ∑ x, f x := by
  constructor
  · rw [transfer]; simp [walk, star_sum, star_div₀]
  · simpa [walk] using transfer r (fun _ ↦ 1) f

variable [NeZero M]
local notation "ζ" => ZMod.stdAddChar

/-- **Positive-exponent torus character.**
A frequency $(a,b)$ evaluated at $(x,y)$ has phase $\exp(2\pi i(ax+by)/M)$. This convention
makes a positive unit translation multiply the mode by a positive-exponent phase.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104;
the Fourier sign convention and mode formulas for the supplied maps are fixed here. -/
noncomputable def mode (k x : Torus M) : ℂ := ζ (k.1 * x.1 + k.2 * x.2)

/-- **Action on one Fourier mode in both directions.**
On $(a,b)$, the directed shear sends the mode to $(a+b,b)$ and the rotation to $(b,-a)$.
The three other labels retain the mode with separate phases. Reversal inverts the two
frequency maps and conjugates the translation phases; repeated terms are added, not erased.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; these transport identities are calculated here from the five source moves. -/
theorem mode_step (a b : ZMod M) (x : Torus M) :
    walk false (mode (a, b)) x = ((1 + ζ a + ζ b) * mode (a, b) x +
      mode (a + b, b) x + mode (b, -a) x) / 5 ∧
    walk true (mode (a, b)) x = ((1 + ζ (-a) + ζ (-b)) * mode (a, b) x +
      mode (a - b, b) x + mode (-b, a) x) / 5 := by
  rcases x with ⟨u, v⟩
  constructor <;> simp only [walk, Fin.sum_univ_five, Bool.false_eq_true, ite_false, ite_true]
  · change (ζ (a * u + b * v) + ζ (a * (u + 1) + b * v) + ζ (a * u + b * (v + 1)) +
      ζ (a * u + b * (u + v)) + ζ (a * (-v) + b * u)) / 5 = _
    rw [show a * (u + 1) + b * v = a + (a * u + b * v) by ring,
      show a * u + b * (v + 1) = b + (a * u + b * v) by ring,
      show a * u + b * (u + v) = (a + b) * u + b * v by ring,
      show a * (-v) + b * u = b * u + (-a) * v by ring]
    simp only [mode, AddChar.map_add_eq_mul]; ring
  · change (ζ (a * u + b * v) + ζ (a * (u - 1) + b * v) + ζ (a * u + b * (v - 1)) +
      ζ (a * u + b * (v - u)) + ζ (a * v + b * (-u))) / 5 = _
    rw [show a * (u - 1) + b * v = -a + (a * u + b * v) by ring,
      show a * u + b * (v - 1) = -b + (a * u + b * v) by ring,
      show a * u + b * (v - u) = (a - b) * u + b * v by ring,
      show a * v + b * (-u) = (-b) * u + a * v by ring]
    simp only [mode, AddChar.map_add_eq_mul]; ring

/-- **Normalized Fourier coefficient.**
Multiply by the negative-frequency character and average over the $M^2$ starting vertices.
With this normalization a character's own coefficient is one, not $M^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; the coefficient normalization is part of the analysis here. -/
noncomputable def coeff (f : Torus M → ℂ) (k : Torus M) :=
  (∑ x, mode (-k) x * f x) / (M : ℂ) ^ 2

private lemma sum_mode (k : Torus M) : (∑ x, mode k x) = if k = 0 then (M : ℂ) ^ 2 else 0 := by
  rcases k with ⟨a, b⟩
  have h := MetaMathlibExt.sum_stdAddChar_dot (N := M) ![a, b]
  rw [← (finTwoArrowEquiv (ZMod M)).symm.sum_comp] at h
  simpa [Fin.sum_univ_two, mode, Prod.ext_iff, funext_iff, Fin.forall_fin_two] using h

private lemma orthog (k l : Torus M) :
    (∑ x, mode (-k) x * mode l x) = if k = l then (M : ℂ) ^ 2 else 0 := by
  have h (x : Torus M) : mode (-k) x * mode l x = mode (l - k) x := by
    simp only [mode, ← AddChar.map_add_eq_mul, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_sub, Prod.snd_sub]
    congr 1; ring
  simp only [h, sum_mode, sub_eq_zero, eq_comm (a := l)]

/-- **Fourier coefficients isolate individual characters.**
For positive modulus, extracting a coefficient from one mode gives the Kronecker delta.
Thus off-diagonal terms in the transported mode are actual different Fourier components.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; character orthogonality for this normalization is verified here. -/
theorem coeff_mode (l k : Torus M) : coeff (mode l) k = if k = l then 1 else 0 := by
  rw [coeff, orthog]; split_ifs <;> simp [NeZero.ne (M : ℂ)]

/-- **Inverse expansion of an arbitrary observable.**
Every array on the torus is the sum of its positive-exponent modes weighted by the
normalized negative-exponent coefficients. There is no extra scale in this synthesis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104;
the inversion identity used to interpret the walk in frequency space is verified here. -/
theorem inversion (f : Torus M → ℂ) (x : Torus M) : (∑ k, coeff f k * mode k x) = f x := by
  have kernel (y : Torus M) : (∑ k, mode (-k) y * mode k x) = if y = x then (M : ℂ) ^ 2 else 0 := by
    convert orthog y x using 2 with k
    simp only [mode, Prod.fst_neg, Prod.snd_neg]; congr 2 <;> ring
  simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul]; rw [sum_comm]
  have swap (k y : Torus M) : mode (-k) y * f y * mode k x =
       f y * (mode (-k) y * mode k x) := by ring
  simp_rw [swap, ← mul_sum, kernel, mul_ite, mul_zero]; simp [NeZero.ne (M : ℂ)]

private lemma combine (f : Torus M → ℂ) (c : ℂ) (k l h : Torus M) :
    (∑ x, ((c * mode (-k) x + mode (-l) x + mode (-h) x) / 5) * f x) / (M : ℂ) ^ 2 =
      (c * coeff f k + coeff f l + coeff f h) / 5 := by
  simp only [coeff, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- **The two full Fourier-side transition operators.**
For an arbitrary observable, the output coefficient at $(a,b)$ uses input coefficients
at $(a,b),(a-b,b),(-b,a)$ in the forward direction. Pulling a single mode forward and
reading a specified output coefficient use inverse frequency maps. The reverse step
has the opposite phases and reads the inverse list. These are exact formulas, including
frequency collisions and composite moduli.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104;
the graph is from the book. Its pair of conjugated Fourier operators is computed here rather than
inferred from the stated expansion. -/
theorem frequency_step (f : Torus M → ℂ) (a b : ZMod M) :
    coeff (walk false f) (a, b) = ((1 + ζ a + ζ b) * coeff f (a, b) +
      coeff f (a - b, b) + coeff f (-b, a)) / 5 ∧
    coeff (walk true f) (a, b) = ((1 + ζ (-a) + ζ (-b)) * coeff f (a, b) +
      coeff f (a + b, b) + coeff f (b, -a)) / 5 := by
  constructor
  · rw [coeff, transfer]; change (∑ x, walk true (mode (-a, -b)) x * f x) / _ = _
    simp_rw [(mode_step (-a) (-b) _).2, neg_neg, show -a - -b = -(a - b) by abel]
    simpa only [Prod.neg_mk, neg_neg] using combine f (1 + ζ a + ζ b) (a, b) (a - b, b) (-b, a)
  · rw [coeff, transfer]; change (∑ x, walk false (mode (-a, -b)) x * f x) / _ = _
    simp_rw [(mode_step (-a) (-b) _).1, neg_neg, ← neg_add]
    simpa only [Prod.neg_mk, neg_neg] using
      combine f (1 + ζ (-a) + ζ (-b)) (a, b) (a + b, b) (b, -a)

private lemma star_mode (k x : Torus M) : star (mode k x) = mode (-k) x := by
  change (starRingEnd ℂ) (ζ _) = _
  rw [← AddChar.map_neg_eq_conj]; simp only [mode, Prod.fst_neg, Prod.snd_neg, neg_mul, neg_add]

private abbrev delta (k l : Torus M) : ℂ := if k = l then 1 else 0
private noncomputable def three (c : ℂ) (k s r x : Torus M) :=
  (c * mode k x + mode s x + mode r x) / 5

private lemma entries (c : ℂ) (k s r h : Torus M) :
    coeff (three c k s r) h = (c * delta h k + delta h s + delta h r) / 5 := by
  have expand (x : Torus M) : mode (-h) x * three c k s r x =
      (c * (mode (-h) x * mode k x) + mode (-h) x * mode s x + mode (-h) x * mode r x) / 5 := by
    dsimp [three]; ring
  rw [coeff]; simp only [expand, ← sum_div, sum_add_distrib, ← mul_sum, orthog]
  have hn : (M : ℂ) ≠ 0 := NeZero.ne _
  split_ifs <;> simp_all <;> field_simp

/-- **Mean squared amplitude on the vertices.**
For the uniform vertex law this is the average of the squared complex norms. In particular
every Fourier character, including the constant character, starts with energy one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; this normalization is used for the mode-specific energy calculation here. -/
noncomputable def energy (f : Torus M → ℂ) : ℝ := (∑ x, ‖f x‖ ^ 2) / (M : ℝ) ^ 2

private lemma energy_three (c : ℂ) (k s r : Torus M) (hsr : s ≠ r) :
    25 * energy (three c k s r) = if k = s ∨ k = r then ‖c + 1‖ ^ 2 + 1 else ‖c‖ ^ 2 + 2 := by
  let f := three c k s r
  have conj (x : Torus M) : star (f x) = three (star c) (-k) (-s) (-r) x := by
    simp only [f, three, star_div₀, star_add, star_mul', star_mode, star_ofNat]
  have H : (energy f : ℂ) = (star c * coeff f k + coeff f s + coeff f r) / 5 := by
    simp only [energy, Complex.sq_norm, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.normSq_eq_conj_mul_self]
    change (∑ x, star (f x) * f x) / _ = _
    simp_rw [conj]; exact combine f (star c) k s r
  apply Complex.ofReal_injective; push_cast
  simp only [f, entries] at H
  split_ifs with he
  · rcases he with rfl | rfl <;>
      simp only [RCLike.star_def, delta, ↓reduceIte, mul_one, hsr, add_zero, hsr.symm,
        mul_zero, zero_add, one_div] at H
    all_goals simp only [Complex.sq_norm, Complex.ofReal_add, Complex.ofReal_one,
      Complex.normSq_eq_conj_mul_self, map_add, map_one]
    all_goals change _ * (energy f : ℂ) = _; rw [H]; ring
  · push Not at he
    simp only [RCLike.star_def, delta, ↓reduceIte, mul_one, he.1, add_zero, he.2, he.1.symm,
      mul_zero, zero_add, hsr, one_div, he.2.symm, hsr.symm] at H
    change _ * (energy f : ℂ) = _
    rw [H, Complex.sq_norm, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
    norm_num; ring

omit [NeZero M] in
private lemma moved_ne {a b : ZMod M} (hn : (a, b) ≠ (0 : Torus M)) : (a + b, b) ≠ (b, -a) := by
  intro e; have h1 : a + b = b := congrArg Prod.fst e; have h2 : b = -a := congrArg Prod.snd e
  have ha : a = 0 := add_right_cancel (h1.trans (zero_add b).symm); simp_all

/-- **Exact energy and strict one-step loss for a nonconstant mode.**
Put $c=1+\zeta^a+\zeta^b$. The shear and rotation images of a nonzero frequency are
distinct. If either fixes the frequency, $25$ times the outgoing energy is $|c+1|^2+1$;
otherwise it is $|c|^2+2$. Thus every such individual input of energy one leaves with
energy at most $17/25$. This concerns one character at a time; it is not a norm bound for the
walk on the whole mean-zero subspace, as a directed spectral gap would need.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104;
the source states expansion of the graph. This exact individual-mode energy and its bound are
derived here and do not prove that source claim. -/
theorem mode_energy (a b : ZMod M) (hn : (a, b) ≠ (0 : Torus M)) :
    let f := walk false (mode (a, b)); let c := 1 + ζ a + ζ b
    energy (mode (a, b)) = 1 ∧
    25 * energy f = (if (a, b) = (a + b, b) ∨ (a, b) = (b, -a) then ‖c + 1‖ ^ 2 + 1
      else ‖c‖ ^ 2 + 2) ∧
    energy f ≤ 17 / 25 := by
  intro f c
  have hf : f = three c (a, b) (a + b, b) (b, -a) := funext fun x ↦ (mode_step a b x).1
  have H := energy_three c (a, b) (a + b, b) (b, -a) (moved_ne hn); rw [← hf] at H
  refine ⟨?_, H, ?_⟩
  · simp [energy, mode, AddChar.norm_apply, Fintype.card_prod, ZMod.card, sq, NeZero.ne (M : ℝ)]
  · have h1 : ‖(1 : ℂ) + ζ a‖ ≤ 2 := by
      simpa [AddChar.norm_apply, ← two_mul] using norm_add_le (1 : ℂ) (ζ a)
    have h3 : ‖c‖ ≤ 3 := by
      dsimp [c]; linarith [norm_add_le (1 + ζ a) (ζ b), AddChar.norm_apply ζ b]
    split_ifs at H
    · have h4 : ‖c + 1‖ ≤ 4 := by linarith [norm_add_le c 1, norm_one (α := ℂ)]
      nlinarith only [H, sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4) |>.mpr h4]
    · nlinarith only [H, sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3) |>.mpr h3]

/-- **Multiplicity of a directed edge.**
Count the labels that send $x$ to $y$, or that retrace $x$ to $y$ when reversal is selected.
This is a count of arcs, not a test for whether the destinations are adjacent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104;
this implements directed multiplicities for its stated degree and reverse-copy construction. -/
def multiplicity (rev : Bool) (x y : Torus M) : ℕ :=
  (univ.filter fun i ↦ (if rev then (port M i).symm else port M i) x = y).card

/-- **The walk is the normalized count matrix.**
In either direction, the walk at a source $x$ is the sum over vertices $y$ of the number of
arcs from $x$ to $y$ (`multiplicity`) times $f(y)$, divided by five. Loops and repeated arcs
are counted with their multiplicity.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §4.3.1,
Construction 4.25, pp. 103–104,
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>;
the identification of the port average with the arc-count matrix is proved here. -/
theorem walk_eq_count (r : Bool) (f : Torus M → ℂ) (x : Torus M) :
    walk r f x = (∑ y, (multiplicity r x y : ℂ) * f y) / 5 := by
  rw [walk, ← sum_fiberwise' univ (fun i ↦ (if r then (port M i).symm else port M i) x) f]
  congr 1; refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_const, nsmul_eq_mul, multiplicity]

/-- **The ten-port rotation map.**
A dart at $v$ is a direction bit and one of the five labels. It follows the selected
permutation (its inverse when the bit is true) and arrives carrying the same label with the
direction bit flipped.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §4.3.1,
Construction 4.25, p. 104,
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>;
the book's reverse-edge modification is encoded here as a rotation map. -/
def tenPort (M : ℕ) : MathlibExt.Combinatorics.RotationMap (Torus M) (Bool × Fin 5) where
  rot p := ((if p.2.1 then (port M p.2.2).symm else port M p.2.2) p.1, (!p.2.1, p.2.2))
  rot_rot := by rintro ⟨v, b, i⟩; cases b <;> simp

/-- **Incoming and outgoing arc counts.**
Each orientation has exactly five outgoing and five incoming arcs at each vertex. Reversal
transposes multiplicity; consequently the ten-port forward-plus-reverse graph is symmetric,
including at a loop where both copies must be kept.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, p. 104; this verifies the regularity and reverse-copy statement for the specified ports. -/
theorem regular (r : Bool) (x : Torus M) :
    (∀ y, multiplicity r x y = multiplicity (!r) y x) ∧
    (∑ y, multiplicity r x y) = 5 ∧ (∑ y, multiplicity r y x) = 5 := by
  have flip (t : Bool) (u v : Torus M) : multiplicity t u v = multiplicity (!t) v u := by
    unfold multiplicity; congr 1; apply filter_congr; intro i _; cases t
    · exact (port M i).eq_symm_apply.symm.trans eq_comm
    · exact (port M i).symm_apply_eq.trans eq_comm
  have row (t : Bool) : (∑ y, multiplicity t x y) = 5 := by
    simp only [multiplicity, card_filter]; rw [sum_comm]; simp
  exact ⟨flip r x, row r, by simpa only [flip r _ x] using row (!r)⟩

/-- **Normalization after adjoining reverse copies.**
Choose a direction bit and one of the five labels; this averages ten arcs even when two
or more labels coincide. The resulting observable is exactly the mean of the forward and
reverse walks, and the summed forward-plus-reverse multiplicity is symmetric. The adjacency
matrix of `tenPort` has entry at $(x,y)$ equal to that summed multiplicity, loops included,
and the mean of the two walks is that matrix applied to $f$ and divided by ten.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, p. 104; this computes the normalized operator for the book's reverse-edge modification. -/
theorem doubled (f : Torus M → ℂ) (x y : Torus M) :
    (∑ j : Bool × Fin 5, f ((if j.1 then (port M j.2).symm else port M j.2) x)) / 10 =
      (walk false f x + walk true f x) / 2 ∧
    multiplicity false x y + multiplicity true x y =
      multiplicity false y x + multiplicity true y x ∧
    (tenPort M).adjMatrix x y = (multiplicity false x y + multiplicity true x y : ℕ) ∧
    (walk false f x + walk true f x) / 2 = (∑ z, ((tenPort M).adjMatrix x z : ℂ) * f z) / 10 := by
  have hA (z : Torus M) :
      (tenPort M).adjMatrix x z = (multiplicity false x z + multiplicity true x z : ℕ) := by
    simp only [MathlibExt.Combinatorics.RotationMap.adjMatrix, tenPort, multiplicity]
    rw [card_filter, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    push_cast; simp only [ite_true]; ring
  refine ⟨?_, ?_, hA y, ?_⟩
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]; dsimp [walk]; ring
  · rw [(regular false x).1 y, (regular true x).1 y]; exact Nat.add_comm ..
  · simp only [walk_eq_count, hA]; push_cast
    simp only [add_mul, sum_add_distrib]; ring

/-- **No nonconstant single mode diagonalizes the directed step.**
At every nonzero frequency, at least one different output frequency has coefficient exactly
$1/5$. In particular the walked mode cannot be a scalar multiple of its input mode. This
assertion leaves open eigenvectors built from linear combinations of characters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104;
the failure of diagonalization in the ordinary character basis is established here for these
specific ports. -/
theorem off_diagonal (a b : ZMod M) (hn : (a, b) ≠ (0 : Torus M)) :
    let k : Torus M := (a, b); let f := walk false (mode k)
    (∃ l ≠ k, coeff f l = 1 / 5) ∧ ¬ ∃ c : ℂ, ∀ x, f x = c * mode k x := by
  intro k f
  have hs := moved_ne hn
  have hf : f = three (1 + ζ a + ζ b) k (a + b, b) (b, -a) := funext fun x ↦ (mode_step a b x).1
  have hit : ∃ l ≠ k, coeff f l = 1 / 5 := by
    rw [hf]; by_cases e : (a + b, b) = k
    · have h := hs.symm; rw [e] at h
      exact ⟨_, h, by simp [entries, delta, h, hs.symm]⟩
    · exact ⟨_, e, by simp [entries, delta, e, hs]⟩
  refine ⟨hit, ?_⟩; rintro ⟨c, h⟩; obtain ⟨l, hl, h1⟩ := hit
  have h2 : coeff f l = c * coeff (mode k) l := by
    rw [funext h]; simp only [coeff, ← mul_div_assoc, mul_sum]; congr 1; apply sum_congr rfl
    intro x _; ring
  rw [h1, coeff_mode, ite_eq_right hl, mul_zero] at h2; norm_num at h2

end Combinatorics.TorusWalk
