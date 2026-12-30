# A reversible classical machine is a state-symbol permutation followed by a shift

Let $\Sigma$ and $Q$ be finite nonempty sets of symbols and states, with $n=|\Sigma|$ and $k=|Q|$. A classical machine on the tape indexed by $\mathbb Z$ is given by a table $f:\Sigma\times Q\to\Sigma\times Q\times\{-1,0,1\}$. If $f(x(i),q)=(b,r,d)$ on a tape $x:\mathbb Z\to\Sigma$ with head at $i$ in state $q$, the machine writes $b$ at $i$, leaves every other cell unchanged, changes the state to $r$, and moves the head to $i+d$. Such a machine is reversible if and only if it first applies a permutation of $\Sigma\times Q$ to the scanned symbol and state without moving the head, then displaces the head by $v(r)$ for some function $v:Q\to\{-1,0,1\}$ of the updated state $r$, without changing the tape or state in this second step. In particular, every reversible classical machine belongs to $\mathrm{EL}(\mathbb Z,n,k)$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Is Classical](classical-turing-machines.md)
- [Elementary Machines](elementary-turing-machines.md)

## Proof depends on

None.

## Sources

- Sebastián Barbieri, Jarkko Kari and Ville Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118, Section 4.2, Proposition 4.4, pp. 30–31.
