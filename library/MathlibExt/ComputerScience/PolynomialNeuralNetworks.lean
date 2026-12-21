/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul

/-!
# Polynomial neural networks for homomorphic inference

`Cslib.MachineLearning.CryptoNets.PolyLayer` describes integer weighted sums, coordinatewise
squares, and finite-window pooling. `Cslib.MachineLearning.CryptoNets.PolyLayer.eval` evaluates
these layers, and `Cslib.MachineLearning.CryptoNets.PolyLayer.squares` counts square activations.
`Cslib.MachineLearning.CryptoNets.PolyNet` composes dimension-compatible layers;
`Cslib.MachineLearning.CryptoNets.PolyNet.eval`,
`Cslib.MachineLearning.CryptoNets.PolyNet.append`, and
`Cslib.MachineLearning.CryptoNets.PolyNet.squares` give its evaluation, concatenation, and count.

The private helpers `Cslib.MachineLearning.CryptoNets.layer_polynomials` and
`Cslib.MachineLearning.CryptoNets.net_polynomials` propagate polynomial degree bounds.
`Cslib.MachineLearning.CryptoNets.layer_weightedSum` writes each square-free layer, including
pooling as a 0/1 matrix with zero bias, as a weighted sum, and
`Cslib.MachineLearning.CryptoNets.net_weightedSum` composes these weighted sums along a
square-free network.
`Cslib.MachineLearning.CryptoNets.eval_append` relates concatenation to evaluation.

## Main results

* `Cslib.MachineLearning.CryptoNets.exists_polynomials_totalDegree_le_and_weightedSum`:
  each output is an integer polynomial of degree at most two to the number of square layers;
  every square-free block has an input-independent weighted-sum representation whose
  substitution preserves the surrounding network's output.

## References

R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted
Data with High Throughput and Accuracy*, ICML 2016, PMLR 48, §2 and §§3.2.1–3.2.5,
https://proceedings.mlr.press/v48/gilad-bachrach16.html.
The earlier polynomial-approximation approach is P. Xie et al., *Crypto-Nets: Neural
Networks over Encrypted Data*, arXiv:1412.6181 (2014).
-/

@[expose] public section

namespace Cslib.MachineLearning.CryptoNets

/-- A layer from $\mathbb{Z}^m$ to $\mathbb{Z}^n$ with input-independent coefficients: a weighted
sum $z \mapsto Wz + b$ with an integer $n \times m$ matrix $W$ and bias $b \in \mathbb{Z}^n$; the
coordinatewise square ($m = n$); or a pooling layer given by a finite window $S_j$ of input
indices for each output $j$. -/
inductive PolyLayer : ℕ → ℕ → Type where
  | weightedSum {m n : ℕ} (weights : Matrix (Fin n) (Fin m) ℤ)
      (bias : Fin n → ℤ) : PolyLayer m n
  | square {n : ℕ} : PolyLayer n n
  | pool {m n : ℕ} (windows : Fin n → Finset (Fin m)) : PolyLayer m n

/-- Evaluate a layer at $z \in \mathbb{Z}^m$: $Wz + b$ for a weighted sum, $(z_j^2)_j$ for the
square layer, and $(\sum_{i \in S_j} z_i)_j$ for pooling. Only the square layer multiplies two
input-dependent values. -/
def PolyLayer.eval {m n : ℕ} (layer : PolyLayer m n) (z : Fin m → ℤ) : Fin n → ℤ :=
  match layer with
  | .weightedSum weights bias => weights.mulVec z + bias
  | .square => fun j => z j * z j
  | .pool windows => fun j => ∑ i ∈ windows j, z i

/-- The contribution of a layer to the number of square layers. -/
def PolyLayer.squares {m n : ℕ} (layer : PolyLayer m n) : ℕ :=
  match layer with
  | .weightedSum _ _ => 0
  | .square => 1
  | .pool _ => 0

/-- A finite feed-forward network with matching consecutive layer dimensions. -/
inductive PolyNet : ℕ → ℕ → Type where
  | nil {n : ℕ} : PolyNet n n
  | cons {m k n : ℕ} (layer : PolyLayer m k) (tail : PolyNet k n) : PolyNet m n

/-- Evaluate the layers in feed-forward order. -/
def PolyNet.eval {m n : ℕ} (net : PolyNet m n) (x : Fin m → ℤ) : Fin n → ℤ :=
  match net with
  | .nil => x
  | .cons layer tail => tail.eval (layer.eval x)

/-- Concatenate two networks with compatible dimensions. -/
def PolyNet.append {m k n : ℕ} (front : PolyNet m k) (back : PolyNet k n) : PolyNet m n :=
  match front with
  | .nil => back
  | .cons layer tail => .cons layer (tail.append back)

/-- Count square layers, independently of the number of affine or pooling layers. -/
def PolyNet.squares {m n : ℕ} (net : PolyNet m n) : ℕ :=
  match net with
  | .nil => 0
  | .cons layer tail => layer.squares + tail.squares

private theorem layer_polynomials {r m n : ℕ} (layer : PolyLayer m n)
    (p : Fin m → MvPolynomial (Fin r) ℤ) (d : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ d) :
    ∃ q : Fin n → MvPolynomial (Fin r) ℤ,
      (∀ x j, MvPolynomial.eval x (q j) =
        layer.eval (fun i => MvPolynomial.eval x (p i)) j) ∧
      (∀ j, (q j).totalDegree ≤ d * 2 ^ layer.squares) := by
  classical
  cases layer with
  | weightedSum weights bias =>
      refine ⟨fun j => (∑ i, MvPolynomial.C (weights j i) * p i) +
        MvPolynomial.C (bias j), ?_, ?_⟩
      · intro x j
        simp [PolyLayer.eval, Matrix.mulVec, dotProduct]
      · intro j
        simp only [PolyLayer.squares, pow_zero, mul_one]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · apply MvPolynomial.totalDegree_finsetSum_le
          intro i _
          exact (MvPolynomial.totalDegree_mul _ _).trans
            (by simpa only [MvPolynomial.totalDegree_C, zero_add] using hp i)
        · simp only [MvPolynomial.totalDegree_C, Nat.zero_le]
  | square =>
      refine ⟨fun j => p j * p j, ?_, ?_⟩
      · intro x j
        simp [PolyLayer.eval]
      · intro j
        simpa [PolyLayer.squares, Nat.mul_succ] using
          (MvPolynomial.totalDegree_mul (p j) (p j)).trans (Nat.add_le_add (hp j) (hp j))
  | pool windows =>
      refine ⟨fun j => ∑ i ∈ windows j, p i, ?_, ?_⟩
      · intro x j
        simp [PolyLayer.eval]
      · intro j
        simpa [PolyLayer.squares] using
          (MvPolynomial.totalDegree_finsetSum_le (fun i (_ : i ∈ windows j) => hp i))

private theorem net_polynomials {r m n : ℕ} (net : PolyNet m n)
    (p : Fin m → MvPolynomial (Fin r) ℤ) (d : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ d) :
    ∃ q : Fin n → MvPolynomial (Fin r) ℤ,
      (∀ x j, MvPolynomial.eval x (q j) =
        net.eval (fun i => MvPolynomial.eval x (p i)) j) ∧
      (∀ j, (q j).totalDegree ≤ d * 2 ^ net.squares) := by
  induction net generalizing d with
  | nil =>
      exact ⟨p, fun _ _ => rfl, by simpa [PolyNet.squares] using hp⟩
  | cons layer tail ih =>
      obtain ⟨q, hq, hqd⟩ := layer_polynomials layer p d hp
      obtain ⟨s, hs, hsd⟩ := ih q (d * 2 ^ layer.squares) hqd
      refine ⟨s, ?_, ?_⟩
      · intro x j
        simpa only [PolyNet.eval, funext (hq x)] using hs x j
      · intro j
        simpa [PolyNet.squares, pow_add, Nat.mul_assoc] using hsd j

private theorem layer_weightedSum {m n : ℕ} (layer : PolyLayer m n)
    (h : layer.squares = 0) :
    ∃ (weights : Matrix (Fin n) (Fin m) ℤ) (bias : Fin n → ℤ),
      ∀ z, layer.eval z = weights.mulVec z + bias := by
  classical
  cases layer with
  | weightedSum weights bias => exact ⟨weights, bias, fun _ => rfl⟩
  | square => simp [PolyLayer.squares] at h
  | pool windows =>
      refine ⟨fun j i => if i ∈ windows j then 1 else 0, 0, ?_⟩
      intro z
      funext j
      simp [PolyLayer.eval, Matrix.mulVec, dotProduct, ite_mul]

private theorem net_weightedSum {m n : ℕ} (net : PolyNet m n)
    (h : net.squares = 0) :
    ∃ (weights : Matrix (Fin n) (Fin m) ℤ) (bias : Fin n → ℤ),
      ∀ z, net.eval z = weights.mulVec z + bias := by
  induction net with
  | nil => exact ⟨1, 0, by intro z; simp [PolyNet.eval]⟩
  | cons layer tail ih =>
      obtain ⟨hl, ht⟩ := Nat.add_eq_zero_iff.mp h
      obtain ⟨u, c, hu⟩ := layer_weightedSum layer hl
      obtain ⟨v, b, hv⟩ := ih ht
      refine ⟨v * u, v.mulVec c + b, ?_⟩
      intro z
      rw [PolyNet.eval, hu z, hv, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

private theorem eval_append {m k n : ℕ} (front : PolyNet m k) (back : PolyNet k n)
    (x : Fin m → ℤ) : (front.append back).eval x = back.eval (front.eval x) := by
  induction front with
  | nil => rfl
  | cons layer tail ih => simpa [PolyNet.append, PolyNet.eval] using ih back (layer.eval x)

/-- **Polynomial semantics of CryptoNets.** Each coordinate of a finite network is an
integer multivariate polynomial of total degree at most `2^L`, where `L` is the number
of square layers. Every square-free network, including any consecutive square-free
block of a larger network, has one integer weighted-sum representation valid for all
inputs; replacing the block preserves the larger network's output. Layer dimensions and
pooling windows are finite; weights and biases are public
integer data independent of the input. The layer syntax and evaluation permit products
of two input-dependent values only at square activations.

The total-degree bound in terms of the number of square layers is derived here for the
integer model. For the layer operations and the collapse of consecutive affine layers, see
R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted Data with High
Throughput and Accuracy*, ICML 2016, PMLR 48, §2 and §§3.2.1–3.2.5,
https://proceedings.mlr.press/v48/gilad-bachrach16.html.
The earlier polynomial-approximation approach is P. Xie et al., *Crypto-Nets: Neural
Networks over Encrypted Data*, arXiv:1412.6181 (2014). -/
public theorem exists_polynomials_totalDegree_le_and_weightedSum {m n : ℕ}
    (net : PolyNet m n) :
    (∃ p : Fin n → MvPolynomial (Fin m) ℤ,
      (∀ (x : Fin m → ℤ) (j : Fin n), MvPolynomial.eval x (p j) = net.eval x j) ∧
      (∀ j : Fin n, (p j).totalDegree ≤ 2 ^ net.squares)) ∧
    (∀ (a b : ℕ) (front : PolyNet m a) (block : PolyNet a b) (back : PolyNet b n),
      net = front.append (block.append back) → block.squares = 0 →
        ∃ (weights : Matrix (Fin b) (Fin a) ℤ) (bias : Fin b → ℤ),
          (∀ z : Fin a → ℤ, block.eval z = weights.mulVec z + bias) ∧
          (∀ x : Fin m → ℤ,
            net.eval x = back.eval (weights.mulVec (front.eval x) + bias))) := by
  constructor
  · obtain ⟨p, hp, hd⟩ := net_polynomials net (fun i => MvPolynomial.X i) 1
      (fun i => by simp)
    refine ⟨p, ?_, ?_⟩
    · simpa using hp
    · simpa using hd
  · intro a b front block back hnet hblock
    obtain ⟨weights, bias, h⟩ := net_weightedSum block hblock
    refine ⟨weights, bias, h, ?_⟩
    intro x
    rw [hnet, eval_append, eval_append, h]

end Cslib.MachineLearning.CryptoNets
