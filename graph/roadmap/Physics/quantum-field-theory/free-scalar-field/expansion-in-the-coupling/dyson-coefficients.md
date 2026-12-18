# The second-order Dyson coefficient between occupation kets

The time triangle specifies which perturbation acts first. It replaces a time-ordered integral over a square by an ordinary integral over half that square, with the later operator on the left.

**Theorem (Dyson expansion through second order).** Fix real times $t_0\le t$. Use the [interaction-picture perturbation](interaction-picture-entries.md) $W_I(s)$ on the [finite-particle domain](../finite-mode-scalar-field.md), with a central formal coupling $g$ multiplying $W_I$. In the Dyson expansion of the time-ordered exponential from $t_0$ to $t$, the terms through degree two are

$$
I-ig\int_{t_0}^t W_I(s)\,ds
-g^2\int_{t_0}^t ds\int_{t_0}^{s}du\;W_I(s)W_I(u).
$$

The identity is coefficientwise between any two occupation kets. The quadratic coefficient of the time-ordered exponential starts as $-\tfrac12\int_{t_0}^t ds\int_{t_0}^t du\,\mathcal T(W_I(s)W_I(u))$. Here $\mathcal T$ places the factor at the later time on the left. Interchanging the dummy variables on the half-square $u>s$ gives the same ordered integral as on $u<s$; the diagonal has measure zero. The two copies cancel the factorial. This is Tong’s Eq. (3.224) with $H_I=gW_I$, not an assertion of convergence for nonzero $g$.

## Expansion

**Derived finite-domain calculation.** Write $C_1(t)$ and $C_2(t)$ for the coefficients of $g$ and $g^2$ in the displayed polynomial. For input occupation $n$ and output occupation $r$, insertion of the occupation basis gives

$$
(C_1(t))_{rn}=-i\int_{t_0}^{t}(W_I(s))_{rn}\,ds,\qquad
(C_2(t))_{rn}=-\sum_h\int_{t_0}^{t}ds\int_{t_0}^{s}du\;(W_I(s))_{rh}(W_I(u))_{hn}.
$$

The sum is over the finite support of $W|n\rangle$: free conjugation changes phases, not supports. For this input, the possible outputs of $C_2$ lie in the union of the supports of $W|h\rangle$ for those $h$. Each entry is an ordinary complex integral of finite sums of smooth phases. Neither an occupation cutoff nor a bounded operator on the full Hilbert space is required.

There is a useful uniqueness check **for this coefficient calculation**, separate from the cited ordered-expansion theorem. Matching powers in the formal evolution equation gives $iC'_1=W_I$ and $iC'_2=W_IC_1$, both with zero initial data at $t_0$. The fundamental theorem of calculus verifies these equations entry by entry (right derivatives at $t_0$). For any two domain-endomorphism solutions with differentiable entries and the same initial data, the difference at first order has zero derivative. Applying the [real mean value theorem](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md) to its real and imaginary parts on $[t_0,t]$ gives zero difference; the right derivative ensures continuity at $t_0$. With the first coefficients equal, the same argument applies at second order. This argument concerns two coefficients only, not existence or uniqueness of an interacting propagator.

## A check that detects reversed time order

Retain a single zero-momentum mode of positive frequency $\omega=m$ and set $W=a+a^\dagger$. For input and output vacuum only the intermediate one-quantum ket contributes. The ordered product has vacuum entry $e^{-i\omega(s-u)}$. For $T=t-t_0=\pi/\omega$ its contribution is

$$
(C_2(t))_{00}=-\int_0^T (T-v)e^{-i\omega v}\,dv=\frac{-2+i\pi}{\omega^2}.
$$

Reversing the operators conjugates the result and changes its imaginary part. In contrast, a number-operator perturbation is diagonal and constant in this picture: on the occupation $n$ its quadratic coefficient is $-(t-t_0)^2 n_q^2/2$ for $W=N_q$. That case checks the area of the triangle, but cannot test the order of the operators.

## Depends on

- [A free real scalar field with a finite mode cutoff](../finite-mode-scalar-field.md)
- [Interaction-picture matrix elements](interaction-picture-entries.md)

## Proof depends on

- [Interaction-picture matrix elements](interaction-picture-entries.md)

## Sources

- David Tong, *Quantum Field Theory*, [§3.1.1, Eqs. (3.216)–(3.217) and (3.221)–(3.224)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html#SS1.SSS1): the ordered expansion, initial condition, and the two halves of the quadratic term. The matrix entries and uniqueness check in the Expansion are derived here, not attributed to Tong as a uniqueness theorem.
- OpenStax, *Calculus*, vol. 1, [§4.4, the Mean Value Theorem](https://openstax.org/books/calculus-volume-1/pages/4-4-the-mean-value-theorem) and [§5.3, the Fundamental Theorem of Calculus, Part 1](https://openstax.org/books/calculus-volume-1/pages/5-3-the-fundamental-theorem-of-calculus), for the scalar calculus used in the Expansion.
