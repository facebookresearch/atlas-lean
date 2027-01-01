# The passive beam-splitter output condition

Fix a number of modes $n \ge 0$ and a real number $\eta$. On the full $n$-mode Fock space $\ell^2(\mathbb N^n;\mathbb C)$, write $|k\rangle$ for the number ket of an occupation $k \in \mathbb N^n$ (the vector with coordinate $1$ at $k$ and $0$ elsewhere) and $T[k,l] = \langle k|T|l\rangle$ for the number-basis entries of a bounded operator $T$, conjugate-linear in the first slot. A state is a bounded positive operator $T$ whose real diagonal entries $\operatorname{Re} T[k,k]$ form a convergent series with sum $1$.

For input numbers $(a,b)$ and output numbers $(k,e)$ of one mode, the amplitude $\kappa_\eta(k,e;a,b)$ is $0$ unless $k+e=a+b$; otherwise it is $\sqrt{k!\,e!/(a!\,b!)}$ times the coefficient of $c^k d^e$ in

$$
\bigl(\sqrt\eta\,c-\sqrt{1-\eta}\,d\bigr)^a\bigl(\sqrt{1-\eta}\,c+\sqrt\eta\,d\bigr)^b ,
$$

with the real square root, which is $0$ at negative arguments. At $\eta=1$ the product is $c^a d^b$, and at $\eta=0$ it is $(-d)^a c^b$. For occupations $k,e,a,b \in \mathbb N^n$, the amplitude $\kappa_\eta(k,e;a,b)$ is the product over the modes $j$ of $\kappa_\eta(k_j,e_j;a_j,b_j)$, with the same $\eta$ in each mode; the empty product is $1$.

Let $A$, $B$ and $C$ be states on the $n$-mode space. For retained occupations $k,l$ and a discarded occupation $e$, let

$$
\beta(k,l,e)=\sum_{a\le k+e}\ \sum_{a'\le l+e}\kappa_\eta(k,e;a,\,k+e-a)\,A[a,a']\,B[k+e-a,\,l+e-a']\,\kappa_\eta(l,e;a',\,l+e-a'),
$$

where $a$ and $a'$ run over the occupations bounded coordinatewise by $k+e$ and $l+e$, and the differences are taken coordinatewise; both sums are finite. Then $C$ is a beam-splitter output of $A$ and $B$ at transmissivity $\eta$ when, for all $k,l \in \mathbb N^n$, the family $(\beta(k,l,e))_{e\in\mathbb N^n}$ is summable with sum $C[k,l]$; summability is part of the condition, not only equality with a sum that is set to $0$ when the family is not summable.

The condition imposes no energy condition, places no restriction on correlations between the modes of either input, and allows every real $\eta$; physical mixing uses $0\le\eta\le1$. For $n=0$ every occupation set has the single, empty element, each sum has one term with amplitude $1$, and the condition reads $C[\varnothing,\varnothing]=A[\varnothing,\varnothing]\,B[\varnothing,\varnothing]$.

## Remarks

The source's claims beyond the statement above. Guha, Erkmen and Shapiro take $2n$ modes of one frequency, with photon annihilation operators $\hat a_1,\dots,\hat a_n$ and $\hat b_1,\dots,\hat b_n$, in a product state $\hat\rho_{\boldsymbol a}\otimes\hat\rho_{\boldsymbol b}$ (arXiv:0710.5666v2, Section II.B). They define the output modes by $\hat{\boldsymbol c}=\sqrt\eta\,\hat{\boldsymbol a}+\sqrt{1-\eta}\,\hat{\boldsymbol b}$ for $0\le\eta\le1$, so that $\hat c_i$ is the output of a lossless beam splitter that mixes $\hat a_i$ and $\hat b_i$ with transmissivity $\eta$ and reflectivity $1-\eta$, and they write $\hat\rho_{\boldsymbol c}$ for the state of the output modes (Section II.B, eq. (12)). They state the beam splitter as an operator relation; the condition above works in the number basis instead, through the substitution of a second output variable $d$, and gives the output state entry by entry as a sum over the discarded occupations. Their entropy photon-number inequality, eqs. (13) and (14), is stated as a conjecture.

Other pages state the definitions used with this condition: [occupation indices](bosonic-fock-states-and-passive-beam-splitters/number-index.md), [the Fock space](bosonic-fock-states-and-passive-beam-splitters/fock.md), [number kets](bosonic-fock-states-and-passive-beam-splitters/number-ket.md), [number-basis entries](bosonic-fock-states-and-passive-beam-splitters/entry.md), [states](bosonic-fock-states-and-passive-beam-splitters/state.md), [finite energy](bosonic-fock-states-and-passive-beam-splitters/finite-energy.md), [spectral entropy](bosonic-fock-states-and-passive-beam-splitters/entropy.md), [the one-mode amplitude](bosonic-fock-states-and-passive-beam-splitters/one-mode-coefficient.md), [the multimode amplitude](bosonic-fock-states-and-passive-beam-splitters/coefficient.md) and [the discarded-number block](bosonic-fock-states-and-passive-beam-splitters/output-block.md).

## Sources

- S. Guha, B. I. Erkmen, J. H. Shapiro, "The Entropy Photon-Number Inequality and its consequences", *2008 Information Theory and Applications Workshop*, 128–130, Section II.B (not read; unverified), <https://doi.org/10.1109/ITA.2008.4601037>. The workshop version of the preprint cited next.
- S. Guha, B. I. Erkmen, J. H. Shapiro, "The Entropy Photon-Number Inequality and its Consequences", arXiv:0710.5666v2 (2007), Section II.B, eq. (12), for the product input state, the beam-splitter relation and the output state, <https://arxiv.org/abs/0710.5666v2>.
