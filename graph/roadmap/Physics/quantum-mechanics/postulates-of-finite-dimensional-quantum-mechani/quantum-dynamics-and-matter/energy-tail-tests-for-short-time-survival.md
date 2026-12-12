# Energy-tail tests for the short-time survival probability

Let $A$ be a self-adjoint Hamiltonian on a separable complex Hilbert space, $\psi$ a unit vector, $\mu(B)=\|E_A(B)\psi\|^2$ its energy distribution, and $p(t)=|\langle\psi,e^{-itA}\psi\rangle|^2$. No domain assumption on $\psi$ is made. The following extended limit always exists:

$$
 \lim_{t\to0}\frac{1-p(t)}{t^2}=
 \begin{cases}\|A\psi\|^2-|\langle\psi,A\psi\rangle|^2,&\psi\in D(A),\\ +\infty,&\psi\notin D(A).\end{cases}
$$

There is a weaker, exact criterion for a survival loss smaller than linear:

$$
 1-p(t)=o(|t|)\ (t\to0)\quad\Longleftrightarrow\quad R\,\mu(\{|\lambda|>R\})\to0\ (R\to\infty).
$$

Under the latter condition, $n$ projections back onto the initial line, at equal time steps over any fixed time $T$, have total survival probability $p(T/n)^n\to1$. This sufficient condition for repeated survival does not even require a finite first absolute energy moment.

## Depends on

- [Spectral integration against a projection-valued measure](../../../../Analysis/operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): $E_A$ is the spectral resolution of $A$. The probability measure $\mu$ has total mass one, and $\psi\in D(A)$ exactly when $\int\lambda^2\,d\mu<\infty$.
- [Infinitesimal generator of a one-parameter unitary group](../../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md): time evolution uses the unitary group $e^{-itA}$, which acts on the whole space even when $A\psi$ is undefined.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): let $X,Y$ be independent with law $\mu$ and put $D=X-Y$. Spectral calculus gives the survival amplitude as $\int e^{-it\lambda}\,d\mu$. Multiplying by its conjugate and using symmetry gives $1-p(t)=\mathbb E[1-\cos(tD)]$. If $X$ has a finite second moment, divide by $t^2$ and dominate by $D^2/2$; the limit is $\mathbb E[D^2]/2=\operatorname{Var}(X)$. The spectral norm and expectation identities give the first branch.
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): if the second moment is infinite, fix $M$ with $\Pr(|Y|\le M)>0$ and restrict to $|X|>2M$, $|Y|\le M$. Independence and $|D|\ge |X|/2$ there force $\mathbb E[D^2]=\infty$. Along every nonzero sequence $t\to0$, Fatou applied to the nonnegative cosine quotients forces an infinite lower limit.
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): write $q_D(R)=\Pr(|D|>R)$ and similarly $q_X$. The triangle inequality gives $q_D(2R)\le2q_X(R)$, while independence gives $q_X(2R)(1-q_X(R))\le q_D(R)$. Hence $Rq(R)\to0$ is equivalent for the two tails. If it holds, $\mathbb E[\min(D^2,R^2)]=2\int_0^R v q_D(v)\,dv=o(R)$. Split the cosine expectation at $R=1/|t|$: the small part is bounded by $t^2\mathbb E[\min(D^2,R^2)]/2$ and the large part by $2q_D(R)$, both $o(|t|)$. Conversely, average $1-p(s)=o(s)$ over $0<s<t$. The average is $\mathbb E[1-\sin(tD)/(tD)]=o(t)$, taking the sinc value one at zero. Its integrand is nonnegative and at least $1/2$ when $|D|\ge2/t$, so $q_D(2/t)=o(t)$. This proves necessity without imposing symmetry on $\mu$.
- [Orthogonal projection onto the line of a unit vector](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): each accepted projection supplies the same scalar amplitude, so the total squared norm is $p(T/n)^n$. Under the tail criterion, $1-p(T/n)^n\le n(1-p(T/n))\to0$. For strictness, realize $A$ as multiplication by $x$ with vector $1$ and probability density proportional to $1/(x^2\log x)$ on $x\ge e$, zero elsewhere. Its tail times $R$ is $O(1/\log R)$ but its first absolute moment diverges.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.11)–(5.12), printed p. 150, for transition probabilities and their spectral Fourier representation; §3.1, (3.26), (3.29)–(3.30), pp. 103–104, for the domain and squared norm. The short-time criteria, repeated-measurement conclusion and infinite-first-moment example are deductions here; the Wiener theorem following (5.12) concerns long times instead.
