/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetOperator
public import MathlibExt.NumberTheory.ModularForms.HeckeDoubleCosetFinite
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Shimura's Hecke operators `T_n` for a group of level `N`

For `N ≥ 1` and a subgroup `Γ` of `SL₂(ℤ)` containing `Γ₁(N)`, on cusp forms of weight `k` for
the image of `Γ` in `GL₂(ℝ)`:

* `CuspForm.heckeTm N hΓ m hm`: `T_m = [Γ diag(1, m) Γ]_k`;
* `CuspForm.heckeTq N hΓ q hq`: `T_q = ∑ [Γ β Γ]_k` over the finitely many double cosets of the
  integral `β` with `det β = q` and `β ≡ diag(1, q) mod N`; `CuspForm.heckeTq_apply_eq_sum`: the
  sum does not depend on the representatives;
* `CuspForm.heckeT N hΓ n hn`: `T_n = T_m T_q`, with `q` the largest divisor of `n` prime to `N`
  (`CuspForm.primeToPart`; `CuspForm.dvd_primeToPart` proves the maximality) and `m = n / q`
  (`CuspForm.levelPart`).

When moreover `Γ ⊆ Γ₀(N)` (a group of level `N`) and `k = 2`, `heckeT` gives Shimura's operators
`T_n`; `heckeTq` is Shimura's `T_q` for `q` prime to `N`, and `heckeTm` is Shimura's `T_m` when
every prime factor of `m` divides `N`. Outside that range the double cosets summed in `heckeTq`
need not be those of Shimura's sum. The double coset operators are those of
`MathlibExt.NumberTheory.ModularForms.DoubleCosetOperator`.

## References

* G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544: §1, p. 525.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Pointwise ModularForm MatrixGroups

namespace CuspForm

variable {k : ℤ}

/-- An integral $2 \times 2$ matrix $\beta$ with $\det \beta \neq 0$, as an element of
$\mathrm{GL}_2(\mathbb{Q})$. -/
noncomputable def intMatrixToGL (β : Matrix (Fin 2) (Fin 2) ℤ) (hβ : β.det ≠ 0) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (β.map (Int.cast : ℤ → ℚ)) (by
    rw [show (β.map (Int.cast : ℤ → ℚ)) = (Int.castRingHom ℚ).mapMatrix β from rfl,
      ← RingHom.map_det, eq_intCast]
    exact_mod_cast hβ)

/-- The image of `intMatrixToGL β hβ` in $\mathrm{GL}_2(\mathbb{R})$ has the entries of $\beta$. -/
theorem coe_map_intMatrixToGL (β : Matrix (Fin 2) (Fin 2) ℤ) (hβ : β.det ≠ 0) :
    ((GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL β hβ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = β.map (Int.cast : ℤ → ℝ) := by
  rw [GeneralLinearGroup.val_map_apply]
  ext i j
  simp [intMatrixToGL]

/-- An integral matrix of positive determinant has positive determinant in
$\mathrm{GL}_2(\mathbb{Q})$. -/
theorem det_intMatrixToGL_pos {β : Matrix (Fin 2) (Fin 2) ℤ} (hβ : 0 < β.det) :
    0 < ((intMatrixToGL β hβ.ne') : Matrix (Fin 2) (Fin 2) ℚ).det := by
  change 0 < (β.map (Int.cast : ℤ → ℚ)).det
  rw [show (β.map (Int.cast : ℤ → ℚ)) = (Int.castRingHom ℚ).mapMatrix β from rfl,
    ← RingHom.map_det, eq_intCast]
  exact_mod_cast hβ

/-- **Double cosets of integral matrices in $\mathrm{GL}_2(\mathbb{R})$.** For a subgroup $\Gamma$
of $\mathrm{SL}_2(\mathbb{Z})$ and an integral matrix $\beta$ with $\det \beta \neq 0$, an element
$x$ of $\mathrm{GL}_2(\mathbb{R})$ lies in the double coset $\Gamma \beta \Gamma$ of the image of
$\Gamma$ if and only if its matrix is the image of an integral matrix of the double coset
$\Gamma \beta \Gamma$ of integral matrices. -/
theorem mem_mul_singleton_mul_iff (Γ : Subgroup SL(2, ℤ)) (β : Matrix (Fin 2) (Fin 2) ℤ)
    (hβ : β.det ≠ 0) (x : GL (Fin 2) ℝ) :
    x ∈ ((Γ.map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL β hβ)} *
        ((Γ.map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) ↔
      ∃ y ∈ ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {β} *
          ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)),
        (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ) := by
  have hc : ∀ γ : SL(2, ℤ), ((SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) := by
    intro γ
    rw [SpecialLinearGroup.mapGL_coe_matrix]
    rfl
  have hmap : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
    fun A B => Matrix.map_mul (f := Int.castRingHom ℝ)
  constructor
  · rintro ⟨_, ⟨_, ⟨γ1, hγ1, rfl⟩, _, rfl, rfl⟩, _, ⟨γ2, hγ2, rfl⟩, rfl⟩
    refine ⟨γ1 * β * γ2, ⟨_, ⟨_, ⟨γ1, hγ1, rfl⟩, β, rfl, rfl⟩, _, ⟨γ2, hγ2, rfl⟩, rfl⟩, ?_⟩
    simp only [Units.val_mul, hmap, hc, coe_map_intMatrixToGL]
  · rintro ⟨_, ⟨_, ⟨_, ⟨γ1, hγ1, rfl⟩, _, rfl, rfl⟩, _, ⟨γ2, hγ2, rfl⟩, rfl⟩, hx⟩
    refine ⟨_, ⟨_, ⟨γ1, hγ1, rfl⟩, _, rfl, rfl⟩, _, ⟨γ2, hγ2, rfl⟩, ?_⟩
    ext : 1
    simp only [Units.val_mul, hx, hmap, hc, coe_map_intMatrixToGL]

/-- Equal double cosets $\Gamma \beta \Gamma = \Gamma \beta' \Gamma$ of integral matrices give equal
double cosets in $\mathrm{GL}_2(\mathbb{R})$. -/
theorem mul_singleton_mul_eq_of_eq (Γ : Subgroup SL(2, ℤ)) {β β' : Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : β.det ≠ 0) (hβ' : β'.det ≠ 0)
    (h : ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {β} *
        ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) =
      ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {β'} *
        ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _))) :
    ((Γ.map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL β hβ)} *
        ((Γ.map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) =
      ((Γ.map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL β' hβ')} *
        ((Γ.map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) := by
  ext x
  rw [mem_mul_singleton_mul_iff, mem_mul_singleton_mul_iff, h]

section Hecke

variable (N : ℕ) [NeZero N] {Γ : Subgroup SL(2, ℤ)} (hΓ : CongruenceSubgroup.Gamma1 N ≤ Γ)

/-- A double coset in the finite set of `CongruenceSubgroup.finite_setOf_doubleCoset_heckeT` is
$\Gamma \beta \Gamma$ for some integral $\beta$ with $\det \beta = q$ and
$\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$. -/
theorem exists_of_mem_toFinset {q : ℕ} (hq : q ≠ 0) {D : Set (Matrix (Fin 2) (Fin 2) ℤ)}
    (hD : D ∈ (CongruenceSubgroup.finite_setOf_doubleCoset_heckeT N hΓ hq).toFinset) :
    ∃ β : Matrix (Fin 2) (Fin 2) ℤ, β.det = q ∧
      β.map (Int.cast : ℤ → ZMod N) = !![1, 0; 0, (q : ZMod N)] ∧
      D = ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {β} *
        ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) :=
  (Set.Finite.mem_toFinset _).1 hD

/-- An integral matrix of determinant $q \neq 0$, $q \in \mathbb{N}$, has positive determinant. -/
theorem det_pos_of_eq {q : ℕ} (hq : q ≠ 0) {β : Matrix (Fin 2) (Fin 2) ℤ} (h : β.det = q) :
    0 < β.det := by
  rw [h]
  exact_mod_cast Nat.pos_of_ne_zero hq

/-- **The operator $T_q$ (Shimura's $T_q$ in weight 2 for $q$ prime to the level).** Let $N \geq 1$,
$\Gamma$ a subgroup of $\mathrm{SL}_2(\mathbb{Z})$ containing $\Gamma_1(N)$ (for a group of level
$N$, $\Gamma_1(N) \subseteq \Gamma \subseteq \Gamma_0(N)$), and $q \geq 1$. On cusp forms of
weight $k$ for (the image in $\mathrm{GL}_2(\mathbb{R})$ of) $\Gamma$,

$$T_q = \sum_{\Gamma \beta \Gamma} [\Gamma \beta \Gamma]_k,$$

the sum over the distinct double cosets $\Gamma \beta \Gamma$ of integral matrices $\beta$ with
$\det \beta = q$ and $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$, which are
finitely many (`CongruenceSubgroup.finite_setOf_doubleCoset_heckeT`); each term is the double coset
operator of a representative, and does not depend on it (`heckeTq_apply_eq_sum`). When
$\Gamma \subseteq \Gamma_0(N)$, $\gcd(q, N) = 1$ and $k = 2$, this is Shimura's $T_q$; outside
that range these double cosets need not be the indices of Shimura's sum.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc.
Japan 25 (1973), 523–544, §1, p. 525 ("$T_q = \sum_\beta [\Gamma \beta \Gamma]_2$, where the
sum is extended over all distinct $\Gamma \beta \Gamma$ with $\det(\beta) = q$,
$\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$"). -/
noncomputable def heckeTq (q : ℕ) (hq : q ≠ 0) :
    CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k →ₗ[ℂ]
      CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k :=
  haveI : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  ∑ D ∈ (CongruenceSubgroup.finite_setOf_doubleCoset_heckeT N hΓ hq).toFinset.attach,
    doubleCosetOperator _
      (intMatrixToGL (exists_of_mem_toFinset N hΓ hq D.2).choose
        (det_pos_of_eq hq (exists_of_mem_toFinset N hΓ hq D.2).choose_spec.1).ne')
      (det_intMatrixToGL_pos (det_pos_of_eq hq (exists_of_mem_toFinset N hΓ hq D.2).choose_spec.1))

/-- **$T_q$ does not depend on the representatives.** For any finite set $B$ of integral matrices
$b$ with $\det b = q$ and $b \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$ containing
exactly one representative of each double coset $\Gamma \beta \Gamma$ of such matrices,
$f \mid T_q = \sum_{b \in B} f \mid [\Gamma b \Gamma]_k$. -/
theorem heckeTq_apply_eq_sum [Γ.FiniteIndex] (q : ℕ) (hq : q ≠ 0)
    (B : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hB : ∀ b ∈ B, b.det = q ∧ b.map (Int.cast : ℤ → ZMod N) = !![1, 0; 0, (q : ZMod N)])
    (hcover : ∀ β : Matrix (Fin 2) (Fin 2) ℤ, β.det = q →
      β.map (Int.cast : ℤ → ZMod N) = !![1, 0; 0, (q : ZMod N)] →
      ∃ b ∈ B, ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {b} *
          ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) =
        ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {β} *
          ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)))
    (hdist : ∀ b ∈ B, ∀ b' ∈ B,
      ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {b} *
          ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) =
        ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) * {b'} *
          ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)) → b = b')
    (f : CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) :
    heckeTq N hΓ q hq f = ∑ b ∈ B.attach, doubleCosetMap (Γ.map (SpecialLinearGroup.mapGL ℝ))
      (intMatrixToGL b (det_pos_of_eq hq (hB b b.2).1).ne') f := by
  classical
  have hfin := CongruenceSubgroup.finite_setOf_doubleCoset_heckeT N hΓ hq
  rw [heckeTq, LinearMap.sum_apply]
  simp only [coe_doubleCosetOperator]
  symm
  refine Finset.sum_bij (fun b _ => ⟨((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) ''
      (Γ : Set _)) * {(b : Matrix (Fin 2) (Fin 2) ℤ)} *
      ((fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)),
      (Set.Finite.mem_toFinset _).2 ⟨b, (hB b b.2).1, (hB b b.2).2, rfl⟩⟩)
    (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · intro b _ b' _ h
    exact Subtype.ext (hdist b b.2 b' b'.2 (congrArg Subtype.val h))
  · intro D _
    obtain ⟨β, hβ, hβN, hD⟩ := exists_of_mem_toFinset N hΓ hq D.2
    obtain ⟨b, hb, hbβ⟩ := hcover β hβ hβN
    exact ⟨⟨b, hb⟩, Finset.mem_attach _ _, Subtype.ext (hbβ.trans hD.symm)⟩
  · intro b _
    apply doubleCosetMap_eq_of_eq
    apply mul_singleton_mul_eq_of_eq
    exact (exists_of_mem_toFinset N hΓ hq
      ((Set.Finite.mem_toFinset _).2 ⟨b, (hB b b.2).1, (hB b b.2).2, rfl⟩)).choose_spec.2.2

/-- $\det \begin{pmatrix} 1 & 0 \\ 0 & m \end{pmatrix} = m$. -/
theorem det_diag_one (m : ℕ) : (!![1, 0; 0, (m : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = m := by
  simp [det_fin_two]

/-- **The operator $T_m = [\Gamma \alpha \Gamma]_k$.** For $N \geq 1$, $\Gamma$ a subgroup of
$\mathrm{SL}_2(\mathbb{Z})$ containing $\Gamma_1(N)$ and $m \geq 1$,
$T_m = [\Gamma \alpha \Gamma]_k$ with $\alpha = \begin{pmatrix} 1 & 0 \\ 0 & m \end{pmatrix}$, on
cusp forms of weight $k$ for $\Gamma$. When $\Gamma \subseteq \Gamma_0(N)$ (a group of level $N$),
every prime factor of $m$ divides $N$ and $k = 2$, this is Shimura's $T_m$.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc.
Japan 25 (1973), 523–544, §1, p. 525 ("$T_m = [\Gamma \alpha \Gamma]_2$ with
$\alpha = \begin{pmatrix} 1 & 0 \\ 0 & m \end{pmatrix}$"). -/
noncomputable def heckeTm (m : ℕ) (hm : m ≠ 0) :
    CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k →ₗ[ℂ]
      CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k :=
  haveI : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  doubleCosetOperator _ (intMatrixToGL !![1, 0; 0, (m : ℤ)] (det_pos_of_eq hm (det_diag_one m)).ne')
    (det_intMatrixToGL_pos (det_pos_of_eq hm (det_diag_one m)))

end Hecke

/-- The part of $n$ prime to $N$, $\prod_{p \nmid N} p^{v_p(n)}$; for $n = 0$ it is $1$. For
$n \neq 0$ it is the largest divisor of $n$ prime to $N$: it divides $n$ (`primeToPart_dvd`), is
prime to $N$ (`coprime_primeToPart`), and every divisor of $n$ prime to $N$ divides it
(`dvd_primeToPart`). -/
noncomputable def primeToPart (N n : ℕ) : ℕ :=
  n.factorization.prod fun p e => if p ∣ N then 1 else p ^ e

/-- The part of $n$ supported on the primes dividing $N$, $\prod_{p \mid N} p^{v_p(n)}$; for $n
\neq 0$
it is $n$ divided by `primeToPart N n` (`levelPart_mul_primeToPart`). -/
noncomputable def levelPart (N n : ℕ) : ℕ :=
  n.factorization.prod fun p e => if p ∣ N then p ^ e else 1

/-- For $n \neq 0$, $n = m q$ with $m$ = `levelPart N n` and $q$ = `primeToPart N n`. -/
theorem levelPart_mul_primeToPart (N : ℕ) {n : ℕ} (hn : n ≠ 0) :
    levelPart N n * primeToPart N n = n := by
  rw [levelPart, primeToPart, ← Finsupp.prod_mul]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  congr 1
  funext p e
  split_ifs <;> simp

theorem primeToPart_ne_zero (N : ℕ) {n : ℕ} (hn : n ≠ 0) : primeToPart N n ≠ 0 :=
  right_ne_zero_of_mul (levelPart_mul_primeToPart N hn ▸ hn)

theorem levelPart_ne_zero (N : ℕ) {n : ℕ} (hn : n ≠ 0) : levelPart N n ≠ 0 :=
  left_ne_zero_of_mul (levelPart_mul_primeToPart N hn ▸ hn)

/-- For $n \neq 0$, `primeToPart N n` divides $n$. -/
theorem primeToPart_dvd (N : ℕ) {n : ℕ} (hn : n ≠ 0) : primeToPart N n ∣ n :=
  Dvd.intro_left _ (levelPart_mul_primeToPart N hn)

/-- `primeToPart N n` is prime to $N$. -/
theorem coprime_primeToPart (N n : ℕ) : Nat.Coprime (primeToPart N n) N := by
  rw [primeToPart, Finsupp.prod]
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  split_ifs with h
  · exact Nat.coprime_one_left N
  · exact ((Nat.Prime.coprime_iff_not_dvd hpp).2 h).pow_left _

/-- A number prime to $N$ is prime to `levelPart N n`. -/
private theorem coprime_levelPart_of_coprime (N n : ℕ) {d : ℕ} (hd : Nat.Coprime d N) :
    Nat.Coprime d (levelPart N n) := by
  rw [levelPart, Finsupp.prod]
  refine Nat.Coprime.prod_right fun p _ => ?_
  split_ifs with h
  · exact (Nat.Coprime.coprime_dvd_right h hd).pow_right _
  · exact Nat.coprime_one_right d

/-- **Maximality of `primeToPart`.** For $n \neq 0$, every divisor $d$ of $n$ prime to $N$ divides
`primeToPart N n`. With `primeToPart_dvd` and `coprime_primeToPart` (proved separately),
`primeToPart N n` is the largest divisor of $n$ prime to $N$. -/
theorem dvd_primeToPart (N : ℕ) {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hdN : Nat.Coprime d N) :
    d ∣ primeToPart N n := by
  rw [← levelPart_mul_primeToPart N hn] at hd
  exact (coprime_levelPart_of_coprime N n hdN).dvd_of_dvd_mul_left hd

section Hecke

variable (N : ℕ) [NeZero N] {Γ : Subgroup SL(2, ℤ)} (hΓ : CongruenceSubgroup.Gamma1 N ≤ Γ)

/-- **Hecke operators $T_n$ (Shimura's in weight 2, for a group of level $N$).** Let $N \geq 1$,
$\Gamma$ a subgroup of $\mathrm{SL}_2(\mathbb{Z})$ containing $\Gamma_1(N)$ (a group of level $N$
when moreover $\Gamma \subseteq \Gamma_0(N)$), and $n \geq 1$. Let $q$ = `primeToPart N n` be the
largest divisor of $n$ prime to $N$ (`primeToPart_dvd`, `coprime_primeToPart`, `dvd_primeToPart`)
and $m$ = `levelPart N n` $= n / q$. On cusp forms of weight $k$ for $\Gamma$,

$$T_n = T_m T_q, \qquad f \mid T_n = (f \mid T_m) \mid T_q,$$

with $T_m = [\Gamma \alpha \Gamma]_k$, $\alpha = \begin{pmatrix} 1 & 0 \\ 0 & m \end{pmatrix}$
(`heckeTm`), and
$T_q$ the sum of the $[\Gamma \beta \Gamma]_k$ over the double cosets of the integral $\beta$ with
$\det \beta = q$, $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$ (`heckeTq`).
When moreover $\Gamma \subseteq \Gamma_0(N)$, for $k = 2$ these are Shimura's operators $T_n$
on $S_2(\Gamma)$.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc.
Japan 25 (1973), 523–544, §1, p. 525 (the definition of $T_n = T_m T_q$). -/
noncomputable def heckeT (n : ℕ) (hn : n ≠ 0) :
    CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k →ₗ[ℂ]
      CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k :=
  heckeTq N hΓ (primeToPart N n) (primeToPart_ne_zero N hn) ∘ₗ
    heckeTm N hΓ (levelPart N n) (levelPart_ne_zero N hn)

/-- $f \mid T_n = (f \mid T_m) \mid T_q$. -/
theorem heckeT_apply (n : ℕ) (hn : n ≠ 0) (f : CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) :
    heckeT N hΓ n hn f = heckeTq N hΓ (primeToPart N n) (primeToPart_ne_zero N hn)
      (heckeTm N hΓ (levelPart N n) (levelPart_ne_zero N hn) f) := rfl

end Hecke

end CuspForm

end
