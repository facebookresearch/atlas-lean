# Popsicle operations on the wrapped Floer telescope

**Theorem (Abouzaid–Seidel, Proposition 3.15, p. 662).** Work in the popsicle construction for one exact graded Pin Lagrangian $L$ in a Liouville domain, over a field $\mathbb K$, in the setup of equations (34)–(40). There $L$ meets the boundary of the domain transversely in a Legendrian submanifold, and the restriction to $L$ of the primitive of the symplectic form vanishes to infinite order along $\partial L$. The Hamiltonian $H$ is positive and is continued over the cylindrical end by the radial coordinate $r$, and the chord hypotheses (37)–(39) hold for $wH$ for **every** integer $w\ge 1$; nonresonance of one slope is not enough, since a multiple of it can be resonant. The popsicle Floer data are regular and gluing compatible and satisfy (25)–(27) and (50). For each integer $w\ge 1$, let $C_w=CF^*(L;wH)$. This is the sum of the orientation lines $\ell_x$ over the set $\mathcal X_w$ of time-one chords of $wH$ from $L$ to itself, with each line placed in the Maslov degree $|x|$. Write $\delta$ for the Floer differential and $\kappa_w:C_w\to C_{w+1}$ for the monotone continuation map. Set

$$
T=\bigoplus_{w\ge 1}(C_w\oplus qC_w),\qquad |q|=-1,\qquad q^2=0,\qquad \partial_q(a+qb)=b.
$$

**Count input (§§3.5–3.6, pp. 655–658; data as in (25)–(27) and (50)).** For arity $d\ge 1$, take $F\subseteq\{1,\ldots,d\}$ and positive integer end weights $w=(w_0,\ldots,w_d)$ with $w_0=\sum_{k=1}^d w_k+|F|$. A popsicle has one output and $d$ ordered inputs on a disk, with a sprinkle (a marked point on the stick from the input to the output) for each input indexed by $F$. Use the perturbed holomorphic maps from these disks with boundary on $L$ and end limits $x^k\in\mathcal X_{w_k}$, with $x^0$ at the output. Write $x=(x^0,\ldots,x^d)$. The rigid degree condition is

$$
|x^0|=\sum_{k=1}^d|x^k|+2-d-|F|.
$$

The $|F|$ inputs multiplied by $q$ each lose one degree, so the resulting coefficient has degree $2-d$ on those shifted inputs (Abouzaid–Seidel, §3.8, p. 661, equations (74)–(75)). Each rigid map gives an orientation-line map $\ell_{x^d}\otimes\cdots\otimes\ell_{x^1}\to\ell_{x^0}$; the signed count $m^{d,F,w}(x)$ is the sum of these maps with the orientations of Abouzaid–Seidel, §§9.4–9.5 (§3.6, pp. 656–657, equations (58) and (62)).

In arity one, $m^{1,\varnothing,(w,w)}(x^0,x^1)$ counts rigid Floer strips modulo $\mathbb R$-translation and is the coefficient of $\delta$ from $\ell_{x^1}$ to $\ell_{x^0}$. The count $m^{1,\{1\},(w+1,w)}(x^0,x^1)$ uses strips with one sprinkle and is the corresponding coefficient of $\kappa_w$ (Abouzaid–Seidel, §3.7, p. 659, equations (66)–(67) and the differential formula between them).

**Operations (§§3.7–3.8, equations (69), (74)–(76), pp. 659, 661).** For each $F,w$, let $\mu^{d,F,w}$ map $(C_{w_d}\oplus qC_{w_d})\otimes\cdots\otimes(C_{w_1}\oplus qC_{w_1})$ to $C_{w_0}\oplus qC_{w_0}$ in degree $2-d$. Its $C_{w_0}$ component vanishes unless the inputs lie in the summands $q^{e_k}C_{w_k}$ with $e_k=1$ for $k\in F$ and $e_k=0$ otherwise. On $q^{e_d}\ell_{x^d}\otimes\cdots\otimes q^{e_1}\ell_{x^1}$ the coefficient in $\ell_{x^0}$ is $(-1)^\star m^{d,F,w}(x)$, using the underlying orientation-line inputs, where

$$
\star=\sum_{j=1}^d j|x^j|+\sum_{j\in F}\sum_{k=j+1}^d (|x^k|-1).
$$

For homogeneous inputs $c_k$, the $qC_{w_0}$ component is determined by

$$
\partial_q\mu^{d,F,w}(c_d,\ldots,c_1)=\sum_{k=1}^d(-1)^{\sum_{j=k+1}^d(|c_j|-1)}\mu^{d,F,w}(c_d,\ldots,c_{k+1},\partial_q c_k,c_{k-1},\ldots,c_1).
$$

Indeed, projection of this equation to $C_{w_0}$ specifies the coefficient of $q$. Extend these maps by zero on other input weights and sum over $F,w$ to obtain $\mu^d$, adding the same-weight term $qb\mapsto(-1)^{|b|+1}b$ only for $d=1$. Thus for homogeneous $a,b\in C_w$,

$$
\mu^1(a+qb)=(-1)^{|a|}\delta a+(-1)^{|b|}\bigl(q\delta b+\kappa_w(b)-b\bigr),
$$

where $\kappa_w(b)$ lies in weight $w+1$. The maps $\mu^d:T^{\otimes d}\to T$ make $T$ an $A_\infty$-algebra: for every $d\ge 1$ and homogeneous $c_1,\ldots,c_d\in T$,

$$
\sum_{s=1}^d\sum_{i=1}^{d-s+1}(-1)^{\sum_{j=1}^{i-1}(|c_j|-1)}\mu^{d-s+1}\bigl(c_d,\ldots,c_{i+s},\mu^s(c_{i+s-1},\ldots,c_i),c_{i-1},\ldots,c_1\bigr)=0.
$$

**Proof outline (§§3.5–3.6 and 3.8).** Fix $F,w,x$ for a moduli space of virtual dimension one. An admissible cut (Definition 3.8 and equations (59)–(60)) inserts an inner disk of arity $s$ into slot $i$ of an outer disk of arity $t=d-s+1$, where $1\le s\le d$ and $1\le i\le t$. The inner sprinkle subset $F_-\subseteq\{1,\ldots,s\}$ is relabeled by $\iota_-(k)=i+k-1$. The outer subset $F_+\subseteq\{1,\ldots,t\}$ is relabeled by $\iota_+(k)=k$ for $k<i$ and $\iota_+(k)=k+s-1$ for $k>i$. If $i\in F_+$, it is relabeled by the unique member of $F$ in $\{i,\ldots,i+s-1\}$ not already assigned to the inner disk. The two relabeled subsets must partition $F$.

The inner output and outer input at slot $i$ share a chord $y\in\mathcal X_{w_{\mathrm{new}}}$ with

$$
w_{\mathrm{new}}=\sum_{k=i}^{i+s-1}w_k+|F_-|,\qquad |y|=\sum_{k=i}^{i+s-1}|x^k|+2-s-|F_-|.
$$

All other weights and chords are inherited: the inner inputs are the cut block, and the outer disk keeps the original output and all inputs outside the block. Let $m_-$ and $m_+$ be the corresponding rigid counts for the inner and outer disks. The signed boundary relation (61) is

$$
\sum_{\text{admissible cuts},\,y}(-1)^\epsilon m_+\circ\bigl(\mathrm{id}^{\otimes(t-i)}\otimes m_-\otimes\mathrm{id}^{\otimes(i-1)}\bigr)=0,
$$

with sign exponent (Abouzaid–Seidel, §3.6, p. 657, equation (62))

$$
\epsilon=si+i+1+t|F_-|+(s+|F_-|)\sum_{k=i+s}^d|x^k|+\#\{(a,b)\in F_+\times F_-:\iota_+(a)<\iota_-(b)\}.
$$

The counted endpoints are pairs of rigid maps on two components. The other boundary contributions cancel by free orientation-reversing involutions (Remark 3.10). Substitution of the orientation signs and the $q$-component rule turns the cut relation into the displayed associativity sum for the count terms. The same $\partial_q$ rule cancels the additional terms from the same-weight unary correction, as in the proof of Proposition 3.15.

## Depends on

- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [The exact Fukaya $A_\infty$-category and Stasheff relations](exact-fukaya-category-and-a-infinity-relations.md)

## Sources

- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, equations (25)–(27), (34)–(40) and (50) (Floer data, brane and Hamiltonian), §3.5 (p. 655, equations (56)–(57)), §3.6 (pp. 656–658, equation (58), Lemma 3.7, Definition 3.8, equations (59)–(62), and Remark 3.10), §3.7 (p. 659, equations (66)–(69)), §3.8 (pp. 661–662, equations (74)–(78) and Proposition 3.15), and §§9.4–9.5 (orientations), [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
