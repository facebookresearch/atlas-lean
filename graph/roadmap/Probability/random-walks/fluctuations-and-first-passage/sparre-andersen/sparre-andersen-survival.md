# Sparre Andersen's universal survival theorem

For a walk started at zero with i.i.d.
symmetric atomless real steps, each positive-time partial sum is atomless and symmetric and
is positive with probability $1/2$. Write $q_n=4^{-n}\binom{2n}{n}$ and let $\tau$ be the
first positive time at which the partial sum is nonpositive. Then $\Pr(\tau>n)=q_n$ for
$n\ge0$ and
$\Pr(\tau=m)=q_m/(2m-1)$ for $m\ge1$. On the complex unit disk the two generating functions
are $(1-z)^{-1/2}$ and $1-\sqrt{1-z}$, respectively, with the principal square root.

## Sources

- E. Sparre Andersen, *On the fluctuations of sums of random variables II* (1954), [Theorem 1, (3.6)–(3.7), pp. 197–198](https://journals.msp.org/mscand/article/download/2916/2915#page=3), for the survival generating function on $|s|<1$, and [Theorem 2, (4.1), its proof, (4.10), and Remark, pp. 200–201](https://journals.msp.org/mscand/article/download/2916/2915#page=6), for the survival coefficient (the case in which all partial sums are positive) and, with $a=1/2$ from the Remark, for $\sum_n\Pr(\tau>n)s^n=(1-s)^{-1/2}$ on $|s|<1$ and the first-passage differences in binomial form. The Remark covers continuous symmetric distribution functions, without a density assumption.
- S. N. Majumdar, *Universal first-passage properties of discrete-time random walks and Lévy flights on a line*, [§III.B, (35)–(36), p. 8](https://arxiv.org/pdf/0912.2586#page=8), [(39)–(42) and the following paragraph, p. 9](https://arxiv.org/pdf/0912.2586#page=9) and [§V, (66)–(68), p. 14](https://arxiv.org/pdf/0912.2586#page=14), for continuous symmetric jump densities; (67)–(68) give the first-passage series $1-\sqrt{1-s}$. The atomless result is proved here beyond Majumdar's continuous-density presentation. Writing the first-passage mass as $q_m/(2m-1)$, and stating both series for complex $z$ with the principal square root, are derived here.
