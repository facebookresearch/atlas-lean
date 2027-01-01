# Joint torque limits as intervals of path acceleration

At a given position and speed on a joint path, each actuator restricts path acceleration. The allowable accelerations satisfy every actuator constraint.

Fix a finite number n ∈ ℕ of joints, a path q : ℝ → ℝⁿ, a position s ∈ ℝ, and a speed v. Let M : ℝⁿ → ℝⁿˣⁿ and h : ℝⁿ × ℝⁿ → ℝⁿ be arbitrary maps in the dynamics τ = M(q)q̈ + h(q, q̇), and let τᵢᵐⁱⁿ, τᵢᵐᵃˣ be torque bounds for every actuator i. The physical setting has q twice differentiable at s, v ≥ 0 and τᵢᵐⁱⁿ ≤ τᵢᵐᵃˣ; the statement below is algebraic and holds without these (in Lean the derivatives are 0 where q is not differentiable, and reversed bounds give empty actuator sets).

Write q_s = q′(s) and q_ss = q″(s). For acceleration u ∈ ℝ, use q̇ = q_s v and q̈ = q_s u + q_ss v². Define A = M(q(s))q_s and B = M(q(s))(q_ss v²) + h(q(s), q_s v). Then the induced torque is τ(u) = Au + B.

For each actuator i, let Iᵢ be the set of accelerations satisfying τᵢᵐⁱⁿ ≤ τᵢ(u) ≤ τᵢᵐᵃˣ. If Aᵢ > 0, then Iᵢ = [(τᵢᵐⁱⁿ − Bᵢ)/Aᵢ, (τᵢᵐᵃˣ − Bᵢ)/Aᵢ]. If Aᵢ < 0, these endpoints are reversed. If Aᵢ = 0, then Iᵢ = ℝ when τᵢᵐⁱⁿ ≤ Bᵢ ≤ τᵢᵐᵃˣ, and Iᵢ = ∅ otherwise.

The feasible acceleration set is ⋂ᵢ Iᵢ. An acceleration belongs to it exactly when τᵢᵐⁱⁿ ≤ Aᵢu + Bᵢ ≤ τᵢᵐᵃˣ for every actuator i. This set may be empty.


## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control* (Cambridge University Press, 2017), [§9.4, Time-Optimal Time Scaling](https://modernrobotics.northwestern.edu/nu-gm-book-resource/9-4-time-optimal-time-scaling-part-1-of-3/). Equations (9.32)–(9.36) treat the dynamics $M(\theta)\ddot\theta + c(\theta, \dot\theta) + g(\theta)$ with $c$ quadratic in the velocity; Lynch and Park assume differentiability of $q$ and $q'$, speed $v \ge 0$, and ordered bounds $\tau_i^{\min} \le \tau_i^{\max}$; the broader statement for an arbitrary lumped force $h$, the zero-coefficient case, and without differentiability, speed-sign, or bound-ordering hypotheses is derived here.
