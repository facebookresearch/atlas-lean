/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.BoundedEngelIndex
public import MathlibExt.Algebra.Lie.BoundedEngelPrime
public import MathlibExt.Algebra.Lie.BoundedEngelCyclic
public import MathlibExt.Algebra.Lie.BoundedEngelDescent
public import MathlibExt.Algebra.Lie.BoundedEngelMarked
public import MathlibExt.Algebra.Lie.BoundedEngelSuperUniform
public import MathlibExt.LinearAlgebra.Multilinear.AlternateColouring
public import MathlibExt.RingTheory.NilBoundedIndex

@[expose] public section

/-!
# A uniform bound for Lie algebras of nilpotent operators

Over a field of characteristic zero, for every `n` there is one length `N` such that every product
of `N` elements of a Lie algebra `L` acts as zero on every `L`-module on which each element of `L`
acts with `n`-th power zero (`uniform_bound`). The proof is an induction on `n`, assembling the
cyclic bound, the transfer identity, the uniform nil index, the Nagata-Higman bound, the alternation
lemma, the bound on words in even and odd letters and the descent on the length of a leading word.
As a consequence, a Lie algebra of operators whose elements satisfy `x ^ m = 0` generates a
nilpotent non-unital associative algebra (`prod_eq_zero_of_uniform`); this is the form of
Zel'manov's theorem on Engel Lie algebras in characteristic zero that the stability proof uses.
-/

namespace LieAlgebra.BoundedEngel.Internal

variable {K : Type} [Field K] [CharZero K]

/-- Products of `N` Lie elements kill each module on which every element has `n`-th power zero. -/
def UniformBound (K : Type) [Field K] (n N : ℕ) : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra K L] (M : Type) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M],
    (∀ (x : L) (v : M), (LieModule.toEnd K L M x ^ n) v = 0) →
    ∀ (xs : List L), xs.length = N → ∀ v : M, (xs.map (LieModule.toEnd K L M)).prod v = 0

/-- The case without odd elements of the word vanishing modulo a prime ideal. -/
private theorem prime_words_even (n m : ℕ) (R : Type) [Ring R] [Algebra K R] (P : TwoSidedIdeal R)
    (hp : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) (E : Submodule K R)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x * y - y * x ∈ E) (hn : ∀ x ∈ E, x ^ n = 0)
    (hs : ∀ (b : R) (xs : List R), xs.length = m → (∀ x ∈ xs, x ∈ E) → (∀ x ∈ xs, x * b ∈ P) →
      ∀ a : R, xs.prod * a * b ∈ P)
    (xs : List R) (hlen : xs.length = m) (hxs : ∀ x ∈ xs, x ∈ E) : xs.prod ∈ P := by
  have hbot (x : R) (hx : x ∈ E ∨ x ∈ (⊥ : Submodule K R)) : x ∈ E := by
    rcases hx with hx | hx
    · exact hx
    · rw [Submodule.mem_bot] at hx
      rw [hx]
      exact E.zero_mem
  refine prime_words (K := K) P hp E ⊥ hE ?_ ?_ n m hn ?_ xs hlen fun x hx => Or.inl (hxs x hx)
  · intro x _ y hy
    rw [Submodule.mem_bot] at hy ⊢
    rw [hy, mul_zero, zero_mul, sub_zero]
  · intro x hx y _
    rw [Submodule.mem_bot] at hx
    rw [hx, zero_mul, mul_zero, add_zero]
    exact E.zero_mem
  · intro b ys hlen' hys hyb a
    exact hs b ys hlen' (fun x hx => hbot x (hys x hx)) hyb a

/-- One step of the induction on the exponent, from the transfer identity, the Nagata-Higman bound
and the descent. -/
private theorem uniform_step (n N : ℕ) (hQ : UniformBound K (n - 1) N)
    (hagg : ∀ N' : ℕ, UniformBound K (n - 1) N' → ∃ m : ℕ, 0 < m ∧
      ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
      (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ n = 0) →
      Algebra.adjoin K (L : Set A) = ⊤ →
      ∀ X : Fin m → A, (∀ j, X j ∈ L) → ∀ a b : A,
        ∃ c : Fin m → A, (List.ofFn X).prod * a * b = ∑ j, c j * X j * b)
    (hNH : ∀ k : ℕ, ∃ H : ℕ, ∀ (A : Type) [Ring A] [Algebra K A] (S : NonUnitalSubalgebra K A),
      (∀ a ∈ S, a ^ k = 0) → ∀ l : List A, l.length = H → (∀ a ∈ l, a ∈ S) → l.prod = 0)
    (hdesc : ∀ m p : ℕ, 0 < m →
      (∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
        (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ n = 0) →
        Algebra.adjoin K (L : Set A) = ⊤ →
        ∀ xs : List L, xs.length = m → ∀ ys : List A, ys.length = p →
          (ys.map fun y => (xs.map fun x : L => (x : A)).prod * y).prod = 0) →
      ∃ N' : ℕ, ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
        (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ n = 0) →
        Algebra.adjoin K (L : Set A) = ⊤ →
        ∀ xs : List L, xs.length = N' → (xs.map fun x : L => (x : A)).prod = 0) :
    ∃ N' : ℕ, UniformBound K n N' := by
  obtain ⟨m, hm, hm'⟩ := hagg N hQ
  obtain ⟨K₀, hK₀⟩ := uniform_index (K := K) n m (fun A _ _ L hL hn hgen X hX a b =>
    hm' A L hL hn hgen X hX a b) (fun R _ _ P hp E hE hn hs xs hlen hxs =>
      prime_words_even (K := K) n m R P hp E hE hn hs xs hlen hxs)
  obtain ⟨p, hp⟩ := principal_of_index (K := K) n m K₀ (hNH K₀) hK₀
  obtain ⟨N', hN'⟩ := hdesc m p hm hp
  exact ⟨N', fun L _ _ M _ _ _ _ hL xs hxs v =>
    uniform_module_of_algebra (K := K) n N' hN' L M hL xs hxs v⟩

/-- The uniform bound for every exponent, from the transfer identity, a nil index bound and the
descent. -/
private theorem uniform_all
    (hagg : ∀ d N' : ℕ, UniformBound K d N' → ∃ m : ℕ, 0 < m ∧
      ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
      (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ (d + 1) = 0) →
      Algebra.adjoin K (L : Set A) = ⊤ →
      ∀ X : Fin m → A, (∀ j, X j ∈ L) → ∀ a b : A,
        ∃ c : Fin m → A, (List.ofFn X).prod * a * b = ∑ j, c j * X j * b)
    (hNH : ∀ k : ℕ, ∃ H : ℕ, ∀ (A : Type) [Ring A] [Algebra K A] (S : NonUnitalSubalgebra K A),
      (∀ a ∈ S, a ^ k = 0) → ∀ l : List A, l.length = H → (∀ a ∈ l, a ∈ S) → l.prod = 0)
    (hdesc : ∀ d N m p : ℕ, UniformBound K d N → 0 < m →
      (∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
        (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ (d + 1) = 0) →
        Algebra.adjoin K (L : Set A) = ⊤ →
        ∀ xs : List L, xs.length = m → ∀ ys : List A, ys.length = p →
          (ys.map fun y => (xs.map fun x : L => (x : A)).prod * y).prod = 0) →
      ∃ N' : ℕ, ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
        (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ (d + 1) = 0) →
        Algebra.adjoin K (L : Set A) = ⊤ →
        ∀ xs : List L, xs.length = N' → (xs.map fun x : L => (x : A)).prod = 0)
    (n : ℕ) : ∃ N : ℕ, UniformBound K n N := by
  induction n with
  | zero =>
    refine ⟨0, fun L _ _ M _ _ _ _ hL xs hxs v => ?_⟩
    rw [List.length_eq_zero_iff.mp hxs, List.map_nil, List.prod_nil, one_apply_eq_self]
    simpa using hL 0 v
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    exact uniform_step (K := K) (n + 1) N (by simpa using hN)
      (fun N' h => hagg n N' (by simpa using h)) hNH (fun m p hm hB => hdesc n N m p hN hm hB)

/-- The transfer identity for every exponent, from the cyclic bound one exponent lower. -/
private theorem agg_of_uniform (d N : ℕ) (hQ : UniformBound K d N) : ∃ m : ℕ, 0 < m ∧
    ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
      (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ (d + 1) = 0) →
      Algebra.adjoin K (L : Set A) = ⊤ →
      ∀ X : Fin m → A, (∀ j, X j ∈ L) → ∀ a b : A,
        ∃ c : Fin m → A, (List.ofFn X).prod * a * b = ∑ j, c j * X j * b := by
  refine ⟨∑ i ∈ Finset.range (d + 1), (i * N + 1), ?_, fun A _ _ L hL hn hgen X hX a b =>
    LieAlgebra.BoundedEngel.product_mul_mem_span d N hQ A L hL hn hgen X hX a b⟩
  rw [Finset.sum_range_succ']
  omega

/-- The alternation lemma in the form used by the descent. -/
private theorem alternation_bound : AlternationBound K := by
  intro V W _ _ _ _ t d T hT hne
  exact MultilinearMap.exists_colouring_alternation_ne_zero t d T hT hne

/-- The word bound in finitely many even and odd letters, from the cyclic bound. -/
private theorem marked_bound_of_cyclic (n m : ℕ)
    (cyc : ∀ (L : Type) [LieRing L] [LieAlgebra K L] (M : Type) [AddCommGroup M] [Module K M]
      [LieRingModule L M] [LieModule K L M],
      (∀ (x : L) (u : M), (LieModule.toEnd K L M x ^ n) u = 0) → ∀ (v : M) (xs : List L),
      (∀ x ∈ xs, ⁅x, v⁆ = 0) → xs.length = m → ∀ ys : List L,
      (xs.map (LieModule.toEnd K L M)).prod ((ys.map (LieModule.toEnd K L M)).prod v) = 0) :
    MarkedBound K n :=
  marked_bound_of_finite_alphabet n fun B _ _ E O hee heo hoo henv hgen ι _ g hg =>
    finite_alphabet n m cyc B E O hee heo hoo henv hgen ι g hg

/-- The word bound at exponent `d + 1` from the uniform bound at exponent `d`. -/
private theorem marked_bound (d N : ℕ) (hQ : UniformBound K d N) : MarkedBound K (d + 1) :=
  marked_bound_of_cyclic (d + 1) _ fun _ _ _ _ _ _ _ _ h v xs hxs hl ys =>
    LieAlgebra.BoundedEngel.cyclic_bound d N hQ h v xs hxs hl ys

/-- From bounded principal right ideals of `m`-words to bounded products. -/
private theorem descent (d N m p : ℕ) (hQ : UniformBound K d N) (hm : 0 < m)
    (hB : ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
      (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ (d + 1) = 0) →
      Algebra.adjoin K (L : Set A) = ⊤ →
      ∀ xs : List L, xs.length = m → ∀ ys : List A, ys.length = p →
        (ys.map fun y => (xs.map fun x : L => (x : A)).prod * y).prod = 0) :
    ∃ N' : ℕ, ∀ (A : Type) [Ring A] [Algebra K A] (L : Submodule K A),
      (∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) → (∀ x ∈ L, x ^ (d + 1) = 0) →
      Algebra.adjoin K (L : Set A) = ⊤ →
      ∀ xs : List L, xs.length = N' → (xs.map fun x : L => (x : A)).prod = 0 :=
  products_of_principal (d + 1) m p hm hB alternation_bound (marked_bound d N hQ)

/-- The uniform bound for every exponent. -/
theorem uniform_bound (n : ℕ) : ∃ N : ℕ, UniformBound K n N :=
  uniform_all agg_of_uniform (MathlibExt.RingTheory.nil_bounded_index K) descent n

section Operators

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In char 0, Lie algebras of operators with `x ^ m = 0` generate nilpotent non-unital algebras. -/
theorem prod_eq_zero_of_uniform
    {V : Type} [AddCommGroup V] [Module K V] (L : LieSubalgebra K (Module.End K V)) (m : ℕ)
    (hm : ∀ x ∈ L, x ^ m = 0) :
    ∃ N : ℕ, ∀ f : Fin N → Module.End K V, (∀ i, f i ∈ L) → (List.ofFn f).prod = 0 := by
  obtain ⟨N, hN⟩ := uniform_bound (K := K) m
  refine ⟨N, fun f hf => LinearMap.ext fun v => ?_⟩
  have hb : ∀ (x : L) (w : V), (LieModule.toEnd K L V x ^ m) w = 0 := by
    intro x w
    rw [LieSubalgebra.toEnd_eq, LieModule.toEnd_module_end, LieHom.id_apply, hm x x.2]
    rfl
  have h := hN L V hb (List.ofFn fun i => (⟨f i, hf i⟩ : L)) (by simp) v
  rw [List.map_ofFn] at h
  convert h using 2
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => LinearMap.ext fun w => rfl))

end Operators

end LieAlgebra.BoundedEngel.Internal
