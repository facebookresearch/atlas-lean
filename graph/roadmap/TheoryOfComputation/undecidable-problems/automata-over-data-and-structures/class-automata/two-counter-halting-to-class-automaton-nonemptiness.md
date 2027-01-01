# Two-counter halting reduces to class-automaton nonemptiness

Consider a machine with a finite set of control states, an initial state $q_0$, a halt state $h$, and two counters with values in $\{0,1,2,\ldots\}$. The halt state has no outgoing instruction. Each other state has at most one instruction: an unconditional jump leaving the counters unchanged; an increment of a specified counter followed by a jump; or a test of a specified counter. A test takes its zero branch without changing the counters if the tested counter is zero, and otherwise decrements that counter and takes its positive branch. Both counters start at zero. Halting means reaching $h$, with no restriction on the final counter values.

**Theorem.** From a finite description of such a machine, one can effectively construct a class automaton on data words whose language is nonempty if and only if the machine halts.

## Proof

Give each control edge its own letter, including separate letters for the zero and positive branches of a test, and adjoin a fresh end marker $\#$. Let $\Sigma$ be the resulting alphabet. For $i\in\{1,2\}$, let $I_i$, $D_i$, and $Z_i$ be the sets of increment, positive-branch decrement, and zero-branch letters for counter $i$. Let $N$ contain the unchanged-counter jump letters and $\#$. The transducer copies its input to its output if and only if the word consists of a finite path of edges from $q_0$ to $h$ followed by exactly one $\#$, at the end. This is a finite-state check: the transducer tracks the current control state and checks the source and target of each edge. It ignores counter values. In particular, it rejects the empty word and permits the one-letter word $\#$ if $q_0=h$.

The class condition checks the token condition on the marked class. Let $U=\Sigma\times\{0\}$, let $U_i=(\Sigma\setminus Z_i)\times\{0\}$, and let $G=N\cup Z_1\cup Z_2$. For any $A\subseteq\Sigma$, write $A^{(1)}=A\times\{1\}$. With juxtaposition denoting concatenation and star denoting Kleene closure, the class condition is the regular language

$$
U^*G^{(1)}U^*\;\cup\;\bigcup_{i=1}^2\left(U^*I_i^{(1)}U_i^*\;\cup\;U^*I_i^{(1)}U_i^*D_i^{(1)}U^*\right).
$$

The first alternative checks a singleton jump, zero test, or end marker. The second checks an increment with no later zero test of that counter. The third checks an increment and its matching decrement, with no intervening zero test of that counter. The expression and transducer are both computable from the instruction table.

**Soundness.** In an accepted data word, after the prefix of length $k$, count tokens of counter $i$ whose increment has occurred but whose matching decrement, if any, has not occurred. Initially this count is zero. At an increment exactly one token is added. At a decrement its marked class contains an earlier increment of the same counter, so that token was live immediately before the decrement and exactly one token is removed. At a zero test of counter $i$, no token of that counter can be live: the test would be strictly between its increment and its matching decrement, or strictly after an unmatched increment. A decrement cannot occur at the test position since the letter sets are disjoint. Other actions leave the token counts unchanged. Induction over the control path therefore identifies these counts with the machine's counter values and shows that each branch is legal. The path ends at $h$.

**Completeness.** Given a halting run, encode its edges and the end marker. Create a new token for each increment, and pair each decrement with any currently live token of the same counter, removing that token from the live set. A legal decrement always has such a token, and a legal zero test occurs with none live for the tested counter. Make each token's one or two positions a separate data class and give each remaining position its own singleton class. These classes satisfy the token condition, and the transducer accepts the control path. Thus the resulting data word is accepted.

## Depends on

- [Class automata on data words and trees](class-automata-on-data-words-and-trees.md)

## Proof depends on

- [Counter tokens as data classes](counter-tokens-as-data-classes.md)

## Sources

- Mikołaj Bojańczyk and Sławomir Lasota, [An extension of data automata that captures XPath](https://arxiv.org/html/1201.0597v2), *Logical Methods in Computer Science* 8(1), article 5, 2012. Section 3, “Comparison to data automata,” identifies the direct two-counter encoding; Example 2 illustrates marked-word regular expressions that inspect the context of a class. The construction above spells out the direct reduction noted there.
