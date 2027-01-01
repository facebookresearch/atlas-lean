# Analytic period rings in Witt coordinates

Let $p$ be prime, $h\ge 1$ an integer, $q=p^h$, $A=W(\mathbb F_q)$ and $E=A[1/p]$. Let $F$ be an algebraically closed complete nonarchimedean field of characteristic $p$ with nontrivial absolute value $|\cdot|$ and a fixed inclusion $\mathbb F_q\subset F$. For $x=\sum_{n\gg-\infty}[x_n]p^n\in W(F)[1/p]$ in Teichmüller coordinates, use the subrings

$$
B^b=\{x:\sup_n |x_n|<\infty\},\qquad B^{b,+}=W(\mathcal O_F)[1/p].
$$

For each real $0<\rho<1$, the function $|x|_\rho=\sup_n |x_n|\rho^n$ is a multiplicative norm on $B^b$. Write $B$ and $B^+$ for the completions of $B^b$ and $B^{b,+}$ for the family of these norms. Then $B^+$ is the closure of $B^{b,+}$ in $B$. The map $\varphi$ sending each coefficient $x_n$ to $x_n^p$ extends to an automorphism of both rings. The Frobenius for $E$ is $\varphi^h$.

## Depends on

- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)

## Proof depends on

- [The Frobenius of a Teichmüller representative](../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/frobenius-and-verschiebung-on-witt-vectors/frobenius-teichmuller-eq.md), for Frobenius on the individual Teichmüller terms
- Bounds on the Witt carries in sums and products, and the dominant-term argument for multiplicativity of the radius norms.
- Extension of the radius-changing maps to the completions and identification of the closed positive subring.

## Expansion

- Control the Teichmüller coordinates of a sum and a product at each radius, including the no-cancellation argument for multiplicativity.
- Relate the two completions by the subspace topology and track the effect of Frobenius and its inverse on the radii.

## Sources

- L. Fargues and J.-M. Fontaine, [*Vector bundles on curves and p-adic Hodge theory*](https://webusers.imj-prg.fr/~laurent.fargues/Durham.pdf#page=6), London Mathematical Society Lecture Note Series 415 (2014), author PDF, §1.2.1, pp. 6–7, Definitions 1.3 and 1.5, Proposition 1.4 and the paragraph after Remark 1.6, for the Witt coordinates, rings, norms, closure and Frobenius; §5.4, p. 31, after Proposition 5.10 for the unramified change from $\mathbb Q_p$ to $E$.
- L. Fargues and J.-M. Fontaine, [*Vector bundles and p-adic Galois representations*](https://webusers.imj-prg.fr/~laurent.fargues/beijingcurve_version_finale.pdf#page=8), AMS/IP Studies in Advanced Mathematics 51, author PDF dated 2011, §§2.1–2.2, pp. 4–5, and §3.1, p. 8, for the subrings and norm formula.
