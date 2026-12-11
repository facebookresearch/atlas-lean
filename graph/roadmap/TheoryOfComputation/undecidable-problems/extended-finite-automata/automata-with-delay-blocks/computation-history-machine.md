# The single-tape Turing machine for computation histories

A deterministic Turing machine in Sipser's convention is a tuple $(Q,\Sigma,\Gamma,\delta,q_0,q_{\rm acc},q_{\rm rej})$. The state set $Q$, input alphabet $\Sigma$ and tape alphabet $\Gamma$ are finite. The tape alphabet contains $\Sigma$ and a blank symbol not in $\Sigma$. The start, accept and reject states belong to $Q$, with $q_{\rm acc}\ne q_{\rm rej}$. The transition function is

$$
\delta:Q\times\Gamma\longrightarrow Q\times\Gamma\times\{L,R\}.
$$

The machine has one tape with a leftmost cell and infinitely many cells to its right. A transition in a nonhalting state reads the scanned symbol, changes state, writes a symbol and moves the head one cell left or right. A left move at the leftmost cell leaves the head there. The accept and reject states halt the machine; their transition entries are not used.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §3.1, Definition 3.3 and the operational convention immediately following it.
