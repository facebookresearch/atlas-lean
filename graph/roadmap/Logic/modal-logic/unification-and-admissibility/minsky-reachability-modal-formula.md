# The modal formula encoding a Minsky reachability query

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md), with starting configuration $\mathfrak a$. For a target configuration $\mathfrak b$, the reduction uses the formula

$$
\psi(\mathfrak b) = (AxP\wedge C(\mathfrak a))\to C(\mathfrak b),
$$

where $C$ and $AxP$ are defined below. All formulas use the [language with a relational box and a universal box](normal-modal-logics-with-the-universal-modality.md), writing $\Diamond$ and $\exists$ for their duals, as well as $\top=\neg\bot$ and $\Diamond^2\theta=\Diamond\Diamond\theta$. The source writes $\mathsf A$ and $\mathsf E$ for $\forall$ and $\exists$.

### Marker formulas

First define the variable-free seed formulas

$$
\begin{aligned}
\alpha &= \Diamond\top\wedge\Box\Diamond\top,& \beta &= \Box\bot,\\
\gamma &= \Diamond\alpha\wedge\Diamond\beta\wedge\neg\Diamond^2\beta,&
\delta &= \neg\gamma\wedge\Diamond\beta\wedge\neg\Diamond^2\beta,\\
\gamma_1 &= \Diamond\gamma\wedge\neg\Diamond^2\gamma\wedge\neg\Diamond\delta,&
\delta_1 &= \Diamond\delta\wedge\neg\Diamond^2\delta,\\
\gamma_2 &= \Diamond\gamma_1\wedge\neg\Diamond^2\gamma_1\wedge\neg\Diamond\delta,&
\delta_2 &= \Diamond\delta_1\wedge\neg\Diamond^2\delta_1.
\end{aligned}
$$

Put $\gamma_0=\gamma$ and $\delta_0=\delta$. For $i\in\{0,1,2\}$ and $j\in\mathbb N$, the chain markers are

$$
\begin{aligned}
\alpha_0^i &= \Diamond\gamma_i\wedge\Diamond\delta_i\wedge\neg\Diamond^2\gamma_i\wedge\neg\Diamond^2\delta_i,\\
\alpha_{j+1}^i &= \Diamond\alpha_j^i\wedge\neg\Diamond^2\alpha_j^i\wedge
\bigwedge_{h\in\{0,1,2\},\,h\ne i}\neg\Diamond\alpha_0^h.
\end{aligned}
$$

For a label $t$ and formulas $\varphi,\chi$, write

$$
\varepsilon(t,\varphi,\chi)=\Diamond\alpha_t^0\wedge\neg\Diamond\alpha_{t+1}^0
\wedge\Diamond\varphi\wedge\neg\Diamond^2\varphi\wedge\Diamond\chi\wedge\neg\Diamond^2\chi.
$$

For $\mathfrak c=\langle t,k,l\rangle$, let $C(\mathfrak c)=\exists\varepsilon(t,\alpha_k^1,\alpha_l^2)$.

### Instruction formulas

Use distinct propositional variables $p_1,p_2$. For $i=1,2$, put $B_i=\bigwedge_{h\in\{0,1,2\},\,h\ne i}\neg\Diamond\alpha_0^h$ and set

$$
\begin{aligned}
S_i &= (\Diamond\alpha_0^i\vee\alpha_0^i)\wedge B_i\wedge p_i\wedge\neg\Diamond p_i,\\
T_i &= \Diamond\alpha_0^i\wedge B_i\wedge\Diamond p_i\wedge\neg\Diamond^2p_i.
\end{aligned}
$$

The source denotes $(S_1,T_1,S_2,T_2)$ by $(\pi_1,\pi_2,\tau_1,\tau_2)$. Write $E_s(U,V)=\exists\varepsilon(s,U,V)$. For each $I$ in $P$, take $AxI$ as follows:

- For $s\to\langle t,1,0\rangle$, take $E_s(S_1,S_2)\to E_t(T_1,S_2)$.
- For $s\to\langle t,0,1\rangle$, take $E_s(S_1,S_2)\to E_t(S_1,T_2)$.
- For $s\to\langle t,-1,0\rangle(\langle t',0,0\rangle)$, take the conjunction of $E_s(T_1,S_2)\to E_t(S_1,S_2)$ and $E_s(\alpha_0^1,S_2)\to E_{t'}(\alpha_0^1,S_2)$.
- For $s\to\langle t,0,-1\rangle(\langle t',0,0\rangle)$, take the conjunction of $E_s(S_1,T_2)\to E_t(S_1,S_2)$ and $E_s(S_1,\alpha_0^2)\to E_{t'}(S_1,\alpha_0^2)$.

The program formula $AxP$ is the conjunction of $AxI$ for $I\in P$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Normal modal logics with the universal modality](normal-modal-logics-with-the-universal-modality.md)

## Proof depends on

None.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, pp. 6–7, the marker, configuration and instruction formulas, the conjunction $AxP$ and the definition of $\psi$ immediately before Lemma 2.6.
