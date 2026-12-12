# Correspondence limit of Bohr transition frequencies

For the Bohr levels $-R/n^2$, the frequency of the transition $n \to n - k$ divided by $k$ times the orbital frequency of the $n$th orbit is $n(2n - k)/\big(2(n - k)^2\big)$, which exceeds $1$ and tends to $1$ as $n \to \infty$; the factor one half in Bohr's rule is the only one with this limit.

Let $R > 0$ and $h > 0$. For integers $n \ge 1$ let $E_n = -R/n^2$ and $f_n = 2R / (h n^3)$, the levels and orbital frequencies of [Bohr's circular orbits](bohr-circular-orbits-of-a-one-electron-atom.md). For $1 \le k < n$ let $\nu_{n, k} = (E_n - E_{n-k}) / h$ be the frequency emitted in the transition from $n$ to $n - k$.

1. $\nu_{n, k} = \dfrac{R}{h} \cdot \dfrac{k(2n - k)}{n^2 (n - k)^2}$.
2. $\dfrac{\nu_{n, k}}{k f_n} = \dfrac{n(2n - k)}{2(n - k)^2} > 1$, and for fixed $k$ this ratio tends to $1$ as $n \to \infty$, with $\dfrac{\nu_{n, k}}{k f_n} - 1 = \dfrac{3k}{2n} + O(n^{-2})$.
3. For $n \ge 2$, $f_n < \nu_{n, 1} < f_{n-1}$: the frequency emitted lies strictly between the orbital frequencies before and after the transition.
4. Let $c>0$. For a mass $m>0$ and Coulomb coupling $q>0$, put $R=mq^2/(2\hbar^2)$, where $\hbar=h/(2\pi)$. Consider any family of circular orbits with positive radii $r_n$ and speeds $v_n$ satisfying $mv_n^2/r_n=q/r_n^2$. Write $E_{c,n}=mv_n^2/2-q/r_n$, $W_{c,n}=-E_{c,n}$ and $f_{c,n}=v_n/(2\pi r_n)$. If $W_{c,n}=cnh f_{c,n}$ for every $n\ge1$, then, with $R_c=R/(4c^2)$, one has $E_{c,n}=-R_c/n^2$ and $f_{c,n}=R_c/(chn^3)$. For $n\ge2$ put $\nu_{c,n,1}=(E_{c,n}-E_{c,n-1})/h$. The ratio $\nu_{c,n,1}/f_{c,n}$ tends to $2c$ as $n\to\infty$, and tends to $1$ if and only if $c=\tfrac12$.

## Sources

- N. Bohr, "On the constitution of atoms and molecules", *Philosophical Magazine*, Series 6, 26 (1913), 1–25, Part I, Section 3, pp. 12–14: the transitions $\tau = N \to N - 1$ and $N \to N - n$ for large $N$, and the choice $f(\tau) = \tau/2$. [doi:10.1080/14786441308634955](https://doi.org/10.1080/14786441308634955)
- Physlib, `QuantumMechanics.HydrogenAtom.transitionFrequency_eq`, the Rydberg formula for the transition frequencies between the same levels. [Physlib/QuantumMechanics/Hydrogen/Rydberg.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean#L274)
