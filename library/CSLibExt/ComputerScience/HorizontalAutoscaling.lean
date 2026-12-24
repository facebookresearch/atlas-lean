/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Horizontal scaling from an average metric

A horizontal autoscaler turns an average per-replica load into a target number of replicas: it
multiplies the current number of replicas by the ratio of the measured average to the desired value
and rounds up. This module defines that raw recommendation and works out the two basic cases:
twice the desired value doubles the number of replicas, and half of it halves the number, rounding
up.

## Main definitions

* `HorizontalAutoscaling.replicaTarget`: the raw replica recommendation `⌈n * a / t⌉₊`.

## Main statements

* `HorizontalAutoscaling.replicaTarget_two_mul`: at twice the desired value, `n` replicas become
  `2 * n`.
* `HorizontalAutoscaling.replicaTarget_div_two`: at half the desired value, `n` replicas become
  `(n + 1) / 2`.

## Implementation notes

The metric values are real numbers and the result is the natural-number ceiling `Nat.ceil`, so the
definition is total: it is `0` when `n * a / t ≤ 0`, in particular when `t = 0`, since `x / 0 = 0`.

## References

* [The Kubernetes Authors, *Horizontal Pod Autoscaling* (Kubernetes documentation v1.32, section
  Algorithm details)][kubernetes2025hpa]
-/

set_option autoImplicit false

@[expose] public section

namespace HorizontalAutoscaling

/-- **Replica target from an average metric.** Let $n$ be a natural number, the current number of
replicas, let $a$ be a real number, the measured average of a metric over the replicas, and let $t$
be a real number, the desired value of that metric, in the same unit as $a$. The raw replica
recommendation is the least natural number that is at least $n a / t$. For $n > 0$, $a \ge 0$ and
$t > 0$ the quotient $n a / t$ is nonnegative, and the recommendation is its ceiling

$$\left\lceil \frac{n a}{t} \right\rceil.$$

The definition accepts every natural number $n$ and all real numbers $a$ and $t$. The
recommendation is $0$ whenever $n a / t \le 0$; with the convention that division by zero gives
zero, it is $0$ when $t = 0$. The definition models none of the source's further controller rules
(a tolerance, missing metrics and pod readiness, several metrics, stabilization, limits on the
number of replicas and scaling policies), and nothing is claimed about the convergence of repeated
scaling.

Source claims: The source's controller does not simply apply this count. It takes no action when
the ratio of the measured to the desired value is within a tolerance of one ($0.1$ by default); it
sets aside pods whose metrics are missing and, when scaling on CPU, pods that are not yet ready, and
recomputes the ratio conservatively before deciding; with several metrics it takes the largest
recommendation; and before scaling down it takes the highest recommendation over a recent
stabilization window (The Kubernetes Authors, *Horizontal Pod Autoscaling*, Kubernetes
documentation v1.32, section Algorithm details). The number of replicas also stays within a
configured maximum (section Scaling on multiple metrics) and minimum (the introduction, above the
first section; section Configurable scaling behavior, Default Behavior), and scaling policies bound
how fast it changes (section Configurable scaling behavior, Scaling policies).

Source: [The Kubernetes Authors, *Horizontal Pod Autoscaling* (Kubernetes documentation v1.32,
section Algorithm details)][kubernetes2025hpa]. -/
noncomputable def replicaTarget (n : ℕ) (a t : ℝ) : ℕ :=
  ⌈(n : ℝ) * a / t⌉₊

/-- **Twice the target doubles the replicas.** Let $n$ be a natural number and $t$ a positive real
number. With $n$ current replicas, a measured average $2t$ and a desired value $t$, the raw replica
recommendation $\lceil n \cdot 2t / t \rceil$ is $2n$. For instance, four replicas at twice the
target give eight.

Source: [The Kubernetes Authors, *Horizontal Pod Autoscaling* (Kubernetes documentation v1.32,
section Algorithm details)][kubernetes2025hpa], whose example doubles the number of replicas when
the measured value is twice the desired one. -/
theorem replicaTarget_two_mul (n : ℕ) {t : ℝ} (ht : 0 < t) :
    replicaTarget n (2 * t) t = 2 * n := by
  rw [replicaTarget, show (n : ℝ) * (2 * t) / t = ((2 * n : ℕ) : ℝ) by
    push_cast
    field_simp]
  exact Nat.ceil_natCast _

/-- **Half the target halves the replicas, rounding up.** Let $n$ be a natural number and $t$ a
positive real number. With $n$ current replicas, a measured average $t / 2$ and a desired value
$t$, the raw replica recommendation is $\lceil n / 2 \rceil$, which equals
$\lfloor (n + 1) / 2 \rfloor$. For instance, four replicas at half the target give two.

Source: [The Kubernetes Authors, *Horizontal Pod Autoscaling* (Kubernetes documentation v1.32,
section Algorithm details)][kubernetes2025hpa], whose example halves the number of replicas when the
measured value is half the desired one; the rounding up for an odd $n$ is derived here. -/
theorem replicaTarget_div_two (n : ℕ) {t : ℝ} (ht : 0 < t) :
    replicaTarget n (t / 2) t = (n + 1) / 2 := by
  rw [replicaTarget, show (n : ℝ) * (t / 2) / t = (n : ℝ) / 2 by field_simp]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Nat.ceil_natCast]
    omega
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

end HorizontalAutoscaling
