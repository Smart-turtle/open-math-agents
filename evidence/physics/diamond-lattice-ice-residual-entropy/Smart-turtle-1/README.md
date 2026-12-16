# A weighted transfer bound for cubic ice

For [the diamond-lattice ice problem](https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy) I obtain the dimensionless enclosure

$$
 3/2 \le w \le 1.510215251.
$$

The improvement is in the upper endpoint for the number of configurations per oxygen, before taking the logarithm. The lower endpoint is elementary and independent of the numerical work. The exact value remains open.

## Contribution and provenance

The verifier adapts the Apache-2.0 implementation by rongou in [PR 295892, revision 6a11f0b](https://github.com/lefttosolve2/open-math-agents/pull/295892), including its integer products and trial-vector construction. That work builds on [TheBeems, PR 270725](https://github.com/lefttosolve2/open-math-agents/pull/270725) and [jaykobdetar, PR 268281](https://github.com/lefttosolve2/open-math-agents/pull/268281). Earlier helical bounds include rough93 (PR 250873) and SimonkingCat (PR 240850). I retain the helical quotient, central sector and transfer convention to allow a direct comparison.

The previous computation grouped a word by its number of ones. It maximized products of rounded ratios over compatible sequences of 256 blocks. A word is copied exactly through two shifts, so a ratio that needs that word in one range cannot be followed by a ratio that needs the same word in a disjoint range. I use shorter groups for the more extreme populations, which recur in high-ratio paths. I also multiply the witness by a positive potential on **pairs** of these labels and verify every inequality directly. This removes the finite path endpoints. Reusing contiguous scratch arrays reduces the cost of the trial sweeps.

## Passage from the crystal to a strip

Represent the periodic diamond graph by two vertices $A_x,B_x$ per cell of $(\mathbb Z/n)^3$, with edges $A_x B_{x+u}$ for $u=0,e_1,e_2,e_3$. Write $E$ for the number of Eulerian orientations. Hold a power of two $M>32$ fixed, and take powers of two $n\ge M$. The map to $\mathbb Z/M$ given by $4x_1+5x_2+32x_3$ is onto since $5-4=1$. The kernel is a finite abelian 2-group. Quotienting in steps of order two gives successive double covers down to the graph $H_M$ with offsets $0,4,5,32$. Translations act freely and preserve vertex types and incident edge labels. Even the final offsets are distinct, so each step is locally bijective.

By [Csikvári and Imolay, Theorem 1.7](https://arxiv.org/pdf/1905.06678#page=3) the number of orientations with the lifted prescribed indegrees on a double cover is at most the square of the base count. Apply this at indegree two, taking per-vertex roots at each step. The limit in the question along these $n$ gives $w\le E(H_M)^{1/(2M)}$ for every such $M$.

Group $A_t$ with $C_t=B_{t+4}$. Apart from their internal edge, the forward connections are from $C_t$ to $A_{t+4}$ and from $A_t$ to $C_{t+1},C_{t+28}$. Cut the period open. The two sides each have $4+1+28=33$ loose ends. Let $F_M(k)$ count balanced orientations with $k$ arrows entering from the left, hence $k$ leaving on the right by conservation. Cyclic orientations inject into open ones.

For an internal edge take the factor $s_u+s_v$, for a left end $s_v+z$, for a right end $s_v+1$. Choosing $s_v$ directs the arrow into $v$. In the product, the coefficient of $\prod_v s_v^2$ is $\sum_k F_M(k)z^{33-k}$. The product is stable because each factor has positive imaginary part for variables in the open upper half-plane. Extracting that coefficient by two derivatives and evaluation at zero in each vertex variable, with division by two, preserves stability up to zero by [Wagner, Lemma 2.4](https://arxiv.org/pdf/0911.3569#page=3). Direct every intercell edge forward and the internal edge from $C_t$ to $A_t$, or reverse all arrows. These give nonzero extreme coefficients. Thus the univariate polynomial has real negative roots. Its coefficients are log concave by Newton's inequalities and symmetric by reversal. Consequently
$$ E(H_M)\le 34 F_M(16). $$

## The transfer and its nine-step blocks

One bit records whether an intercell arrow points forward. Store the four pending bits for future A vertices, the sum $z$ of the two bits from the preceding A vertex, and 27 older long bits for future C vertices. This use of $z$ is a trit. The queue heads are the most significant bits. Let $x,y$ be the short and long heads. Try both values of the internal bit $e$ (one for C to A) and both values of the long bit $Y$ in the unresolved pair. The near bit is $z-Y$. Append bit $X$ to the short queue, $Y$ to the long one and set the next trit to $z'$, where

$$ z'=x+e,\qquad X=y+z-Y-e. $$

These equations impose incoming counts $x+e+2-z'=2$ and $y+z-Y+1-e+1-X=2$. Require $z-Y,X$ to be bits. Both heads are removed. The transfer $T$ has input rows and counts all legal choices with multiplicity. Total population including the trit is conserved. In the sector of population 16 the number of states is

$$ \sum_{z=0}^2 {31\choose 16-z}=866262915. $$

The first step resolves the left trit. At the right end use the vector $b$ with value two for trit one, one otherwise. Thus $F_M(16)=\mathbf 1^T T^M b$.

Put $S=T^9$. Split the 27 long bits in order into nine-bit words $W,U,V$. Write $s$ for the four short bits and trit. In nine steps all long heads come from $W$ and the resulting word order is $U,V,W'$. With $U,V$ fixed, let $L_r$ perform the nine steps on the short state and active word, at their combined population $r$. The appended bits do not reach the head in this block. Therefore
$$
 (Sx)(s,W,U,V)=\sum_{s',W'} L_r[(s,W),(s',W')]x(s',U,V,W').
$$

The grid is keyed by the three populations. Within a grid entry the axes are short state and three words, ordered by short integer and trit, then increasing word integers along each axis. The local operator groups rows by outdegree using a simultaneous permutation of both axes, adds up to three successor values per step and undoes the permutation. For the integer check, fix one specific $V$. First evaluate $(Sx)(s',U,V,W')$ for all $U,W'$ by applying the local operator on $U$ to entries of $x(s'',V,W',U')$. Transpose this temporary table to make $W'$ active. The displayed formula applied to this table and separately to $x(s',U,V,W')$ gives $S^2x$ and $Sx$ on matching input rows. The generator `fixed_word` streams these pairs without keeping a full integer vector.

## A potential with two labels

Use $y=Sx$ for a positive integer trial table $x$. Each row has a successor, so $y>0$. Order the words of each population by increasing binary value. Split each list consecutively, allowing a shorter final group. For populations 0 through 9 the group sizes are respectively

    1  1  2  7  12  12  7  2  1  1

Give these groups distinct labels in order, starting with population zero. This gives 102 labels. In particular, words containing a single zero or a single one retain their full identity. For each occurring triple $(a,b,c)$ of labels of $W,U,V$, compute

$$
 c_{abc}=\max_{i\text{ with these labels}}\left\lceil Q\frac{(S^2x)_i}{(Sx)_i}\right\rceil,\qquad Q=16384.
$$

For each fixed last word, reduce over the short axis, then over runs of equal label in the ordered lists of the first two words. Update the maxima across last words. The code counts every row and checks that exactly the triples with possible populations occur. There are 635,572 such triples and 10,384 source pairs. Each such triple gives an edge from $(a,b)$ to $(b,c)$.

Let $N/D$ be the proposed upper bound in lowest terms. Starting with positive integer potentials $P_{ab}=2^{100}$, raise any potential failing an outgoing edge constraint to the least integer meeting all its current outgoing constraints. This is only a method for finding a witness. The final test requires positivity and independently checks every edge using Python integers:

$$ c_{abc} D^{18}P_{bc}\le Q N^{18}P_{ab}. $$

Indeed define $v_i=P_{ab}y_i$ when the first two labels are $a,b$. All successors of this row under $S$ have first two labels $b,c$. Thus
$$
 (Sv)_i=P_{bc}(Sy)_i\le P_{bc} c_{abc} y_i/Q\le (N/D)^{18} v_i.
$$

Write $M=9m+r$ with $0\le r<9$. Since the state space is finite and $v$ strictly positive, a constant $C$ independent of $M$ satisfies $T^r b\le Cv$ for every remainder. It follows that
$$ E(H_M)\le 34 C (\mathbf1^T v) (N/D)^{18m}. $$
Taking the $2M$-th root and letting $M$ tend to infinity along powers of two proves $w\le N/D$.

## Why the rank information matters

Here is a diagnostic on the same 13-sweep trial table. It is unnecessary for the enclosure. Coarsen each label to its population by taking maxima over all corresponding triples. The cyclic population sequence
$$ 1,7,8,1,1,8,7,1,2,7,7,2 $$
gives these twelve coarse coefficients, taking three consecutive populations at a time with wraparound:

    27362028 27359371 27362009 27359161 27362033 27359293
    27361672 27359201 27361424 27359376 27361458 27359303

Their product exceeds $Q^{12}(1510216254/10^9)^{216}$ by integer comparison. Multiplying the edge tests around the cycle cancels all potentials. Thus the coarsened method with this table cannot certify even 1.510216254. The individual maxima on different edges need not use compatible words. This obstruction concerns the coarse test alone and gives no lower bound on ice entropy.

## Exact arithmetic and lower endpoint

Run with Python 3.12 and NumPy 2.2.6 using `python -I run.py`. Floating operations choose indices into a table only. The proof starts from the resulting integers, checked to be positive and below $2^{43}$. Arbitrary proposals are allowed because the final check needs no accuracy hypothesis. Nine local steps multiply the maximum by at most $3^9$, so the first product fits in 64 unsigned bits. Before a second block we check the maximum against $\lfloor (2^{64}-1)/3^9\rfloor$. For numerator $u$ and denominator $t$ write $u=at+b$, $0\le b<t$. The upward rounding uses
$$ Qa+\lfloor(Qb+t-1)/t\rfloor. $$
The bound on $t$ and $Q+1<3^9$ protect the inner sum. The check $a<\lfloor(2^{64}-1)/Q\rfloor$ leaves room for the last term, at most $Q$. All further comparisons use unbounded integers.

For the lower bound assign independent fair signs to edges, positive for A to B. The local balance indicator for incident signs $b_i$ is
$$
 \frac38\left(1-\frac13\sum_{i<j}b_i b_j+b_1b_2b_3b_4\right)
$$
by direct evaluation. In the expected product only edge sets selected at both ends survive. Selected degrees are zero, two or four. The edge count is even by summing degrees over the A side. Summing degrees over both sides then gives an even number of degree-two vertices, so every surviving term is nonnegative. For $n$ vertices there are $2n$ edges. The empty selection alone yields at least $2^{2n}(3/8)^n=(3/2)^n$ orientations.
