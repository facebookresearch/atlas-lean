# Pointwise truth of finite HyperMTL matrices

Fix a finite set $AP$ of atomic propositions and an infinite supply $V$ of trace variables. A finite timed word is a sequence $\rho=((\sigma_i,\tau_i))_{i=1}^n$ with $n\ge 0$, labels $\sigma_i\subseteq AP$, and timestamps $\tau_i\in\mathbb R_{\ge 0}$ satisfying $\tau_i<\tau_{i+1}$ for $1\le i<n$. Write $E(\rho)=\{\tau_i:1\le i\le n\}$. Let $T$ be any set of such words, and let $\Pi$ be a partial map from $V$ to such words, defined on every variable occurring in the matrix being evaluated. Set $E_\pi=E(\Pi(\pi))$ for each assigned $\pi$ and $E=\bigcup_{\rho\in\operatorname{ran}(\Pi)} E(\rho)$, the event times of all assigned words. In particular, $E$ is empty for the empty assignment.

A matrix in negation normal form is built from $\top,\bot,\top_\pi,\bot_\pi,p_\pi,\neg p_\pi$ with $p\in AP$ and $\pi\in V$, using conjunction, disjunction, and the binary operators $\mathsf U_I,\mathsf S_I,\widetilde{\mathsf U}_I,\widetilde{\mathsf S}_I$. Here $I\subseteq\mathbb R_{\ge 0}$ is an interval containing more than one point, with endpoints in $\mathbb Z_{\ge 0}\cup\{\infty\}$. The tilded operators are the syntactic duals: pushing a negation through either form of until or since switches to the other form and negates both operands.

For any $t\in\mathbb R_{\ge 0}$, define $(T,t)\models^\Pi\psi$ recursively as follows. The literals $\top$ and $\bot$ hold exactly when $t\in E$ and $t\notin E$, respectively; $\top_\pi$ and $\bot_\pi$ hold exactly when $t\in E_\pi$ and $t\notin E_\pi$, respectively. The literals $p_\pi$ and $\neg p_\pi$ both require an event at $t$ on $\Pi(\pi)$; the former requires its label to contain $p$, and the latter requires its label not to contain $p$. Conjunction holds when both operands hold at $t$, and disjunction holds when at least one does.

For either until operator, the candidate times are $u\in E$ with $u>t$ and $u-t\in I$. For either since operator, they are $u\in E$ with $u<t$ and $t-u\in I$. For each candidate $u$, the intervening times are the members of $E$ strictly between $t$ and $u$. The formula $\alpha\,\mathsf U_I\,\beta$ or $\alpha\,\mathsf S_I\,\beta$ holds exactly when some candidate satisfies $\beta$ and every intervening time for that candidate satisfies $\alpha$. The formula $\alpha\,\widetilde{\mathsf U}_I\,\beta$ or $\alpha\,\widetilde{\mathsf S}_I\,\beta$ holds exactly when each candidate either satisfies $\beta$ itself or has an intervening time satisfying $\alpha$. All operand evaluations use the same $T$ and $\Pi$. These matrix clauses apply in both the asynchronous and synchronous semantics; the modes differ in which traces the quantifiers may assign.

## Depends on

None.

## Proof depends on

None.

## Sources

- H.-M. Ho, R. Zhou, and T. M. Jones, "On Verifying Timed Hyperproperties", TIME (2019), LIPIcs 147, article 20, doi:10.4230/LIPIcs.TIME.2019.20, §2: timed words (pp. 20:4–5), MTL literals and temporal duals (pp. 20:5–6), trace assignments and asynchronous satisfaction (pp. 20:6–7), and synchronous semantics (p. 20:8).
