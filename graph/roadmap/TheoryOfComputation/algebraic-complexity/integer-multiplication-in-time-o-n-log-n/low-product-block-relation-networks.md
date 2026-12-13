# Block relation networks for the low product bits

Fix a natural $n$ and a positive integer $b$ and write $m=\lceil n/b\rceil$. An $n$-bit word is read most significant bit first, at positions $0,\dots,n-1$; position $i$ lies in block $\lfloor (n-1-i)/b\rfloor$, so block $0$ holds the $b$ least significant bits and there are $m$ blocks. The *low product word* of two $n$-bit words $x,y$ is the word of the lowest $n$ bits of the product of the numbers they denote, most significant bit first.

A *block relation network* $G$ for $(n,b)$ consists of a finite set $V$ of vertices, a finite set of directed edges, each with a source and a target in $V$ (loops allowed) and a width $w(e)\in\mathbb N$, and two injective maps $\mathrm{in},\mathrm{out}:\{0,\dots,m-1\}\to V$, the input and output terminals of the blocks. The degree of a vertex is the number of edges leaving it plus the number of edges entering it, so a loop counts twice. For a natural $D$, the network is *$D$-bounded* if every vertex has degree at most $D$ and every edge has width at most $Db$.

A vertex $v$ sees its incident edges, the input bits in the blocks $j$ with $\mathrm{in}(j)=v$ and the output bits in the blocks $j$ with $\mathrm{out}(j)=v$. A *relation* on $G$ assigns to every vertex $v$ a predicate on a label for each incident edge (a bit string of the edge's width, the same label at both ends of a loop), the input bits $v$ sees and the output bits $v$ sees. With a relation $R$, the network *attains* the output $z$ on the input $x$, both $n$-bit words, if some labelling of all edges by bit strings of their widths satisfies the predicate of $R$ at every vertex, with the bits of $x$ and of $z$ in the blocks at the terminals.

For a family of relations $R_y$ on $G$ indexed by the $n$-bit words $y$, a pair $(x,y)$ of $n$-bit words is *good* if, under $R_y$ and on the input $x$, exactly one output $z$ is attained and this $z$ differs from the low product word of $x$ and $y$ in at most $n/100$ positions. The *good density* of the family is the fraction of the $2^{2n}$ pairs that are good. The relations may depend arbitrarily on the second factor $y$; the first factor $x$ enters only through the input terminals.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [blocks, networks, degrees, bounded networks, relations, attained outputs and good pairs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Tables.lean#L11-L49), [words, the low product word and errors](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Machine.lean#L11-L17) and [density over input pairs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Machine.lean#L90-L93).
