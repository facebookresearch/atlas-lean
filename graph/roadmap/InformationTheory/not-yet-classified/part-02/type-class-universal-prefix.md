# Fitingof's type-class prefix code

For words of fixed length $n$ over a nonempty finite
alphabet, a type is the multiset of letters in a word. Let $K$ count the types and $B_s$ count
the words of type $s$. The assignment $Q(w)=1/(K B_s)$ is a probability law, giving each type
the same mass. Without knowing a source distribution, one binary prefix code assigns every
word of type $s$ exactly $\lceil\log_2(K B_s)\rceil$ bits. In particular its overhead above
$\log_2 B_s$ is less than $1+\log_2 K$, and $K\le(n+1)^{|A|}$ for alphabet $A$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §13.2, (13.6)–(13.7), pp. 246–247, gives Fitingof’s type-class assignment and logarithmic overhead. Applying the binary prefix-length rule on p. 244 gives the ceiling here. This formalization proves the finite type-count bound and strict overhead for every blocklength. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
