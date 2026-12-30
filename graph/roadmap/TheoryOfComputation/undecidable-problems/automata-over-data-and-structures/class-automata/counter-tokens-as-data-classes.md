# Counter tokens as data classes

Let $\Sigma$ be a finite alphabet partitioned into the sets $I_i$, $D_i$, and $Z_i$ for $i\in\{1,2\}$, and a set $N$. These sets may be empty. The letters in $I_i$, $D_i$, and $Z_i$ represent increment, decrement, and zero-test actions for counter $i$, respectively. Letters in $N$ do not act on either counter. Positions of a word are numbered in increasing order starting at $1$.

A data word $(w,\sim)$ over $\Sigma$ satisfies the *token condition* if every data class has one of the following forms:

1. A singleton whose letter lies in $N\cup Z_1\cup Z_2$.
2. For some $i\in\{1,2\}$, a singleton at a position $p$ whose letter lies in $I_i$, with no position labeled by a letter in $Z_i$ strictly after $p$.
3. For some $i\in\{1,2\}$, a pair of positions $p<d$ whose letters lie in $I_i$ and $D_i$, respectively, with no position labeled by a letter in $Z_i$ strictly between $p$ and $d$.

A class of the second or third form represents one token of counter $i$. It is created at $p$ and removed at $d$ if it has a matching decrement. In the singleton case it remains live through the end of the word. In particular, the condition does not require the counters to be zero at the end. This condition checks token lifetimes, not the machine's finite-control path.

## Depends on

- [Class automata on data words and trees](class-automata-on-data-words-and-trees.md)

## Sources

- Mikołaj Bojańczyk and Sławomir Lasota, [An extension of data automata that captures XPath](https://arxiv.org/html/1201.0597v2), *Logical Methods in Computer Science* 8(1), article 5, 2012. Section 3, Example 2, illustrates regular conditions on the unmarked positions between marked positions; “Comparison to data automata” notes the direct reduction by encoding two-counter runs. The token convention above specifies such an encoding; it is not a definition quoted from the paper.
