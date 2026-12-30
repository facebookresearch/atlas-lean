/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Reconstruction.Circuits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Security of the Nisan–Wigderson generator

`nw_reconstruction` is the reconstruction step of the Nisan–Wigderson generator: if no circuit
of size $s + c_0 m (2^a + 1)$ agrees with $g$ on more than a $1/2 + \varepsilon/m$ fraction of
the inputs, and the index sets $S_0, \dots, S_{m-1}$ pairwise share at most $a$ positions, then
no circuit of size $s$ distinguishes the output of the generator from uniform bits with
advantage more than $\varepsilon$. The proof gives $c_0 = 10$.

Vadhan's notes (§7.9, p. 279) credit the generator and its analysis to Nisan and Wigderson.

## References

* [S. Vadhan, *Pseudorandomness* (§7.3.2, Proposition 7.16; §7.4.2, Theorem 7.24; §7.9,
  p. 279)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.2,
  Lemma 16.19)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson

open Cslib.Complexity.Classes FlatCircuit

set_option autoImplicit false

-- The value $1$ for true and $0$ for false, as a rational number.
private def ind (b : Bool) : ℚ := if b then 1 else 0

-- Hybrid $i$: the first $i$ bits from the map `G` at seed `z`, the remaining bits from `u`.
private def hybrid {d m : ℕ} (G : (Fin d → Bool) → Fin m → Bool) (i : ℕ) (z : Fin d → Bool)
    (u : Fin m → Bool) : Fin m → Bool :=
  fun j => if j.val < i then G z j else u j

-- Number of pairs (seed, uniform bits) on which the test accepts hybrid $i$.
private def hybCount {d m : ℕ} (T : (Fin m → Bool) → Bool) (G : (Fin d → Bool) → Fin m → Bool)
    (i : ℕ) : ℚ :=
  ∑ z, ∑ u, ind (T (hybrid G i z u))

-- Yao's predictor for bit `i`, XOR-ed with the constant `c`.
private def predictor {d m : ℕ} (T : (Fin m → Bool) → Bool) (G : (Fin d → Bool) → Fin m → Bool)
    (i : Fin m) (c : Bool) (z : Fin d → Bool) (u : Fin m → Bool) : Bool :=
  xor (T (hybrid G i z u)) (xor (!u i) c)

-- Number of pairs on which the predictor guesses bit `i` correctly.
private def predCount {d m : ℕ} (T : (Fin m → Bool) → Bool) (G : (Fin d → Bool) → Fin m → Bool)
    (i : Fin m) (c : Bool) : ℚ :=
  ∑ z, ∑ u, ind (predictor T G i c z u == G z i)

private def flipAt {m : ℕ} (i : Fin m) (u : Fin m → Bool) : Fin m → Bool :=
  Function.update u i (!u i)

private theorem flipAt_involutive {m : ℕ} (i : Fin m) : Function.Involutive (flipAt i) := by
  intro u
  simp [flipAt]

private theorem pair_identity {d m : ℕ} (T : (Fin m → Bool) → Bool)
    (G : (Fin d → Bool) → Fin m → Bool) (i : Fin m) (z : Fin d → Bool) (u : Fin m → Bool) :
    ind (predictor T G i false z u == G z i) +
        ind (predictor T G i false z (flipAt i u) == G z i) =
      1 + ind (T (hybrid G (i.val + 1) z u)) + ind (T (hybrid G (i.val + 1) z (flipAt i u))) -
        ind (T (hybrid G i z u)) - ind (T (hybrid G i z (flipAt i u))) := by
  set Y := hybrid G (i.val + 1) z u with hYdef
  have hY : hybrid G (i.val + 1) z (flipAt i u) = Y := by
    funext j
    simp only [hYdef, hybrid]
    by_cases hlt : j.val < i.val + 1
    · simp only [hlt, ite_true]
    · have hj : j ≠ i := fun h => hlt (by rw [h]; omega)
      simp only [hlt, ite_false, flipAt, Function.update_of_ne hj]
  have hupd : ∀ v : Fin m → Bool, (∀ j, j ≠ i → v j = u j) →
      hybrid G i z v = Function.update Y i (v i) := by
    intro v hv
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hybrid]
    · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      simp only [hYdef, hybrid]
      by_cases hlt : j.val < i.val
      · have hlt' : j.val < i.val + 1 := by omega
        simp only [hlt, hlt', ite_true]
      · have hlt' : ¬ j.val < i.val + 1 := by omega
        simp only [hlt, hlt', ite_false, hv j hj]
  have h0 : hybrid G i z u = Function.update Y i (u i) := hupd u fun _ _ => rfl
  have h1 : hybrid G i z (flipAt i u) = Function.update Y i (!u i) := by
    rw [hupd (flipAt i u) fun j hj => by simp [flipAt, Function.update_of_ne hj]]
    simp [flipAt]
  have hb : Y = Function.update Y i (G z i) := by
    rw [eq_comm, Function.update_eq_self_iff]
    simp [hYdef, hybrid]
  have hfi : (flipAt i u) i = !u i := by simp [flipAt]
  obtain ⟨p0, hp0⟩ : ∃ p, T (Function.update Y i false) = p := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p, T (Function.update Y i true) = p := ⟨_, rfl⟩
  have hP : ∀ t, T (Function.update Y i t) = cond t p1 p0 := by
    intro t
    cases t
    · exact hp0
    · exact hp1
  unfold predictor
  have hTY : T Y = T (Function.update Y i (G z i)) := congrArg T hb
  rw [hY, h0, h1, hfi, hTY]
  simp only [hP]
  cases u i <;> cases G z i <;> cases p0 <;> cases p1 <;> norm_num [ind]

private theorem predCount_false {d m : ℕ} (T : (Fin m → Bool) → Bool)
    (G : (Fin d → Bool) → Fin m → Bool) (i : Fin m) :
    2 * predCount T G i false =
      2 ^ d * 2 ^ m + 2 * (hybCount T G (i.val + 1) - hybCount T G i.val) := by
  let e : Equiv.Perm (Fin m → Bool) := Function.Involutive.toPerm _ (flipAt_involutive i)
  have hz : ∀ z : Fin d → Bool,
      2 * ∑ u, ind (predictor T G i false z u == G z i) =
        2 ^ m + 2 * ∑ u, ind (T (hybrid G (i.val + 1) z u)) -
          2 * ∑ u, ind (T (hybrid G i z u)) := by
    intro z
    have e1 := Equiv.sum_comp e fun u => ind (predictor T G i false z u == G z i)
    have e2 := Equiv.sum_comp e fun u => ind (T (hybrid G (i.val + 1) z u))
    have e3 := Equiv.sum_comp e fun u => ind (T (hybrid G i z u))
    have hs := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => pair_identity T G i z u
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
    simp only [e, Function.Involutive.coe_toPerm] at e1 e2 e3
    have hc : (∑ _u : Fin m → Bool, (1 : ℚ)) = 2 ^ m := by simp
    rw [e1, e2, e3, hc] at hs
    linarith
  unfold predCount hybCount
  rw [Finset.mul_sum, Finset.sum_congr rfl fun z _ => hz z, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp
  ring

private theorem predCount_true {d m : ℕ} (T : (Fin m → Bool) → Bool)
    (G : (Fin d → Bool) → Fin m → Bool) (i : Fin m) :
    predCount T G i true = 2 ^ d * 2 ^ m - predCount T G i false := by
  have h : ∀ z u, ind (predictor T G i true z u == G z i) =
      1 - ind (predictor T G i false z u == G z i) := by
    intro z u
    unfold predictor
    cases T (hybrid G i z u) <;> cases u i <;> cases G z i <;> norm_num [ind]
  unfold predCount
  simp only [h, Finset.sum_sub_distrib]
  simp

private theorem hybCount_m {d m : ℕ} (T : (Fin m → Bool) → Bool)
    (G : (Fin d → Bool) → Fin m → Bool) :
    hybCount T G m = 2 ^ m * ∑ z, ind (T (G z)) := by
  have h : ∀ z u, hybrid G m z u = G z := fun z u => funext fun j => by simp [hybrid]
  unfold hybCount
  simp [h, Finset.mul_sum]

private theorem hybCount_zero {d m : ℕ} (T : (Fin m → Bool) → Bool)
    (G : (Fin d → Bool) → Fin m → Bool) :
    hybCount T G 0 = 2 ^ d * ∑ u, ind (T u) := by
  have h : ∀ z u, hybrid G 0 z u = u := fun z u => funext fun j => by simp [hybrid]
  unfold hybCount
  simp [h]

private theorem exists_predictor {d m : ℕ} (T : (Fin m → Bool) → Bool)
    (G : (Fin d → Bool) → Fin m → Bool) (hm : 0 < m) (ε : ℚ)
    (hgap : ε < |(∑ z, ind (T (G z))) / 2 ^ d - (∑ u, ind (T u)) / 2 ^ m|) :
    ∃ i : Fin m, ∃ c : Bool, (1 / 2 + ε / m) * (2 ^ d * 2 ^ m) < predCount T G i c := by
  set N : ℚ := 2 ^ d * 2 ^ m with hN
  have hNpos : 0 < N := by positivity
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  set H := hybCount T G with hH
  have hend : (∑ z, ind (T (G z))) / 2 ^ d - (∑ u, ind (T u)) / 2 ^ m = (H m - H 0) / N := by
    rw [hH, hybCount_m, hybCount_zero, hN]
    field_simp
  have htel : H m - H 0 = ∑ i : Fin m, (H (i.val + 1) - H i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => H (k + 1) - H k) m]
    exact (Finset.sum_range_sub _ m).symm
  have hlin : (1 / 2 + ε / m) * N = N / 2 + ε / m * N := by ring
  by_contra hno
  push Not at hno
  have hbound : ∀ i : Fin m, |H (i.val + 1) - H i.val| ≤ ε / m * N := by
    intro i
    have h0 := hno i false
    have h1 := hno i true
    have e0 := predCount_false T G i
    have e1 := predCount_true T G i
    rw [← hN, ← hH] at e0
    rw [← hN] at e1
    rw [abs_le]
    constructor <;> linarith
  have hsum : |H m - H 0| ≤ ε * N := by
    rw [htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hbound i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rfl
  rw [hend, abs_div, abs_of_pos hNpos, lt_div_iff₀ hNpos] at hgap
  linarith

-- Summing over a seed through its restriction to the positions of an injective map.
private theorem sum_extend {ℓ d : ℕ} (S' : Fin ℓ → Fin d) (hS : Function.Injective S')
    (F : (Fin d → Bool) → ℚ) :
    ∑ z₀ : Fin d → Bool, ∑ w : Fin ℓ → Bool, F (Function.extend S' w z₀) =
      2 ^ ℓ * ∑ z, F z := by
  have L1 : ∀ (w : Fin ℓ → Bool) (z₀ : Fin d → Bool), Function.extend S' w z₀ ∘ S' = w :=
    fun w z₀ => funext fun p => hS.extend_apply w z₀ p
  have L2 : ∀ (w : Fin ℓ → Bool) (z₀ : Fin d → Bool),
      Function.extend S' (z₀ ∘ S') (Function.extend S' w z₀) = z₀ := by
    intro w z₀
    funext k
    by_cases hk : ∃ p, S' p = k
    · obtain ⟨p, rfl⟩ := hk
      simp [hS.extend_apply]
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
  let e : (Fin d → Bool) × (Fin ℓ → Bool) ≃ (Fin d → Bool) × (Fin ℓ → Bool) :=
    { toFun := fun q => (Function.extend S' q.2 q.1, q.1 ∘ S')
      invFun := fun q => (Function.extend S' q.2 q.1, q.1 ∘ S')
      left_inv := fun q => Prod.ext (L2 q.2 q.1) (L1 q.2 q.1)
      right_inv := fun q => Prod.ext (L2 q.2 q.1) (L1 q.2 q.1) }
  have h := Equiv.sum_comp e fun q => F q.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [e, Equiv.coe_fn_mk] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

private theorem acceptCount_eq_sum {d m : ℕ} (D : List (ACGate m))
    (G : (Fin d → Bool) → Fin m → Bool) :
    (acceptCount D G : ℚ) = ∑ z, ind (output D (G z)) := by
  unfold acceptCount
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases h : (circuitEval D (G z)).getLast? with _ | b
  · simp [ind, output, h]
  · cases b <;> simp [ind, output, h]

/-- **Security of the Nisan–Wigderson generator.** There is a constant $c_0$ such that the
following holds. Let $m > 0$, let $S_0, \dots, S_{m-1}$ be injective maps from
$\{0, \dots, \ell-1\}$ to $\{0, \dots, d-1\}$ whose images pairwise share at most $a$ elements,
and let $g$ be a function on $\ell$ bits such that every mod-free well-formed circuit with at most
$s + c_0 m (2^a + 1)$ gates agrees with $g$ on at most $(1/2 + \varepsilon/m) 2^\ell$ inputs. Then
for every mod-free well-formed circuit $D$ on $m$ inputs with at most $s$ gates, the probability
that $D$ accepts the output of the Nisan–Wigderson generator on a uniform seed of $d$ bits and
the probability that $D$ accepts $m$ uniform bits differ by at most $\varepsilon$.

Source: [S. Vadhan, *Pseudorandomness* (§7.4.2, Theorem 7.24)][vadhan2012pseudorandomness], which
proves security against circuits of size $t = s - m a 2^a$ from hardness against size $s$. The
bound stated here, hardness against $s + c_0 m (2^a + 1)$ gates for well-formed mod-free flat
circuits giving security against $s$ gates, is derived here. -/
public theorem nw_reconstruction : ∃ c₀ : ℕ, ∀ (ℓ d m a s : ℕ) (S : Fin m → Fin ℓ → Fin d),
    0 < m → (∀ i, Function.Injective (S i)) →
    (∀ i j, i ≠ j → (Finset.univ.image (S i) ∩ Finset.univ.image (S j)).card ≤ a) →
    ∀ (g : (Fin ℓ → Bool) → Bool) (ε : ℚ),
      (∀ C : List (ACGate ℓ), IsCircuit C → C.length ≤ s + c₀ * m * (2 ^ a + 1) →
        (agreeCount C g : ℚ) ≤ (1 / 2 + ε / m) * 2 ^ ℓ) →
      ∀ D : List (ACGate m), IsCircuit D → D.length ≤ s →
        |(acceptCount D (nwGen S g) : ℚ) / 2 ^ d -
          (acceptCount (d := m) D id : ℚ) / 2 ^ m| ≤ ε := by
  -- The hybrid argument: a distinguisher with advantage more than `ε` has advantage more than
  -- `ε / m` between two neighbouring hybrids, which turns it into a predictor of the next output
  -- bit. Averaging over the seed bits outside `S i` and the uniform bits fixes them; each earlier
  -- output bit then depends on at most `a` input bits and is computed by a lookup circuit of size
  -- at most `10 * 2 ^ a`.
  refine ⟨10, ?_⟩
  intro ℓ d m a s S hm hinj hdes g ε hhard D hD hDs
  by_contra hgap
  push Not at hgap
  set T : (Fin m → Bool) → Bool := output D with hT
  set G := nwGen S g with hGdef
  rw [acceptCount_eq_sum, acceptCount_eq_sum] at hgap
  obtain ⟨i, c, hpred⟩ := exists_predictor T G hm ε hgap
  have hG : ∀ (w : Fin ℓ → Bool) (z₀ : Fin d → Bool), G (Function.extend (S i) w z₀) i = g w :=
    fun w z₀ => by
      simp only [hGdef, nwGen]
      congr 1
      exact funext fun p => (hinj i).extend_apply w z₀ p
  -- Averaging: some fixing of the seed outside `S i` and of the uniform bits is good.
  obtain ⟨z₀, u, hzu⟩ : ∃ (z₀ : Fin d → Bool) (u : Fin m → Bool), (1 / 2 + ε / m) * 2 ^ ℓ <
      ∑ w, ind (predictor T G i c (Function.extend (S i) w z₀) u == g w) := by
    have hsum := sum_extend (S i) (hinj i) fun z => ∑ u, ind (predictor T G i c z u == G z i)
    simp only [hG] at hsum
    have hlt : ∑ _z₀ : Fin d → Bool, ∑ _u : Fin m → Bool, (1 / 2 + ε / m) * (2 : ℚ) ^ ℓ <
        ∑ z₀ : Fin d → Bool, ∑ u : Fin m → Bool,
          ∑ w, ind (predictor T G i c (Function.extend (S i) w z₀) u == g w) := by
      have hsw : ∀ z₀ : Fin d → Bool, ∑ w : Fin ℓ → Bool, ∑ u : Fin m → Bool,
          ind (predictor T G i c (Function.extend (S i) w z₀) u == g w) =
            ∑ u : Fin m → Bool, ∑ w : Fin ℓ → Bool,
              ind (predictor T G i c (Function.extend (S i) w z₀) u == g w) :=
        fun z₀ => Finset.sum_comm
      simp only [hsw] at hsum
      rw [hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      unfold predCount at hpred
      push_cast
      have h2 : (0 : ℚ) < 2 ^ ℓ := by positivity
      nlinarith
    obtain ⟨z₀, -, hz₀⟩ := Finset.exists_lt_of_sum_lt hlt
    obtain ⟨u, -, hu⟩ := Finset.exists_lt_of_sum_lt hz₀
    exact ⟨z₀, u, hu⟩
  -- The circuit: lookup circuits for the hybrid bits, substituted into `D`.
  let Lj : Fin m → List (Fin ℓ) := fun j =>
    if j.val < i.val then (Finset.univ.filter fun p => S i p ∈ Finset.univ.image (S j)).toList
    else []
  let yb : Fin m → (Fin ℓ → Bool) → Bool := fun j w =>
    hybrid G i (Function.extend (S i) w z₀) u j
  have hdep : ∀ j (w w' : Fin ℓ → Bool), (∀ p ∈ Lj j, w p = w' p) → yb j w = yb j w' := by
    intro j w w' hww
    simp only [yb, hybrid]
    split_ifs with hj
    · simp only [hGdef, nwGen]
      congr 1
      funext k
      simp only [Function.comp_apply]
      by_cases hk : ∃ p, S i p = S j k
      · obtain ⟨p, hp⟩ := hk
        rw [← hp, (hinj i).extend_apply, (hinj i).extend_apply]
        apply hww
        simp only [Lj, hj, ite_true, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image]
        exact ⟨k, hp.symm⟩
      · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
    · rfl
  have hlen : ∀ j, (Lj j).length ≤ a := by
    intro j
    simp only [Lj]
    split_ifs with hj
    · rw [Finset.length_toList]
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hj
      refine le_trans ?_ (hdes i j hne)
      rw [← Finset.card_image_of_injective _ (hinj i)]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      obtain ⟨p, ⟨q, hq⟩, rfl⟩ := hx
      exact ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
    · simp
  have hspec := fun j => lookupCircuit_spec (Lj j) (yb j) (hdep j)
  let bits : Fin m → List (ACGate ℓ) := fun j => lookupCircuit (Lj j) (yb j)
  let k := xor (!u i) c
  let F := substCircuit (xorConst k (padOutput D)) bits
  have hFc : Computes F fun w => xor (T fun j => yb j w) k :=
    computes_substCircuit (computes_xorConst k (computes_padOutput D)) fun j => (hspec j).1
  have hpadne : padOutput D ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  have hFcirc : IsCircuit F :=
    isCircuit_substCircuit (isCircuit_xorConst k (isCircuit_padOutput hD) hpadne)
      (fun j => (hspec j).2.1) fun j => ne_nil_of_computes (hspec j).1
  have hbits : ∀ j, (bits j).length ≤ 10 * 2 ^ a := by
    intro j
    have h1 := (hspec j).2.2
    have h2 : 2 ^ (Lj j).length ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (hlen j)
    change (lookupCircuit (Lj j) (yb j)).length ≤ 10 * 2 ^ a
    omega
  have hFlen : F.length ≤ s + 10 * m * (2 ^ a + 1) := by
    have h1 : (∑ j, (bits j).length) ≤ m * (10 * 2 ^ a) := by
      calc (∑ j, (bits j).length) ≤ ∑ _j : Fin m, 10 * 2 ^ a := Finset.sum_le_sum fun j _ => hbits j
        _ = m * (10 * 2 ^ a) := by simp
    have h2 := length_xorConst_le k (padOutput D)
    rw [length_padOutput] at h2
    have h3 : F.length = (∑ j, (bits j).length) + (xorConst k (padOutput D)).length :=
      length_substCircuit _ _
    have h4 : 10 * m * (2 ^ a + 1) = m * (10 * 2 ^ a) + 10 * m := by ring
    rw [h4]
    omega
  have hagree : (agreeCount F g : ℚ) =
      ∑ w, ind (predictor T G i c (Function.extend (S i) w z₀) u == g w) := by
    unfold agreeCount
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hFc w]
    simp only [Option.some.injEq]
    change (if xor (T fun j => yb j w) k = g w then (1 : ℚ) else 0) =
      ind (xor (T fun j => yb j w) k == g w)
    cases xor (T fun j => yb j w) k <;> cases g w <;> rfl
  have := hhard F hFcirc hFlen
  rw [hagree] at this
  linarith

end Cslib.Complexity.NisanWigderson
