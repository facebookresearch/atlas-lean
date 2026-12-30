# The three padded word codings preserve non-Borelness

Let $a,b,E,A,B,0,F$ be distinct letters, and set $\Sigma=\{a,b\}$, $\Gamma=\Sigma\cup\{E\}$, $\Delta=\Gamma\cup\{A,B,0\}$, and $\Omega=\Delta\cup\{F\}$. Each infinite-word space has the product topology of its discrete alphabet. Set $S=12^3$ and $K=9699690$. For an input word $x=x_1x_2\cdots$, define $\theta_S:\Sigma^\omega\to\Gamma^\omega$, $h_K:\Gamma^\omega\to\Delta^\omega$, and $\phi_K:\Delta^\omega\to\Omega^\omega$ by concatenating, in increasing order of $n\ge 1$, the blocks $x_n E^{S^n}$, $A0^{K^n}x_n B0^{K^{n+1}}$, and $F^{K-1}x_n$, respectively. An exponent on a letter denotes that many copies of the letter. For $T\subseteq\Sigma^\omega$, put

$$
T_1=\theta_S(T)\cup\bigl(\Gamma^\omega\setminus\theta_S(\Sigma^\omega)\bigr),\qquad
T_2=h_K(T_1)\cup\bigl(\Delta^\omega\setminus h_K(\Gamma^\omega)\bigr).
$$

If $T$ is not Borel in $\Sigma^\omega$, then $\phi_K(T_2)\cup\bigl(\Omega^\omega\setminus\phi_K(\Delta^\omega)\bigr)$ is not Borel in $\Omega^\omega$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", RAIRO - Theoretical Informatics and Applications 43(2), 2009, pp. 339–364, doi:10.1051/ita/2009001, arXiv:0901.0373v1, pp. 9–11, coding definitions around Lemmas 3.7–3.8; p. 17, successive non-Borelness arguments in the second case of the proof of Theorem 3.21.
