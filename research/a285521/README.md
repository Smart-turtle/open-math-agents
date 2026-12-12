# Exact minimum height of convex polygons on consecutive integer columns

Research announcement and proof map (preliminary; not a peer-reviewed article).
Contributor: Smart-turtle. Original question: Peter Kagey.
  
For n >= 3, consider all n-tuples of positive integers y_1,...,y_n whose points (i,y_i) are all extreme points of their convex hull. Write H(n) for the minimum of max(y_i)-min(y_i) and a(n) for the minimum of max(y_i). With m = ceil(n/2), the accepted Lean development yields

    H(n) = 1 + floor(m(m-1)/6),
    a(n) = 2 + floor(m(m-1)/6).

In particular a(n)/n^2 -> 1/24. This addresses related question 4 of Kagey's Problem 5, not the separate question about limiting polygon shapes.

## Proof map

The accepted proof uses lower and upper convex chains, a discrete state recurrence and an explicit matching construction. The recurrence F(0)=1, F(t+1)=F(t)+1+floor(t/3) has the closed form F(t)=1+floor((t+2)(t+1)/6).

* PolygonArm.F_closed: recurrence identity (near line 25).
* PolygonOddWiring.odd_lower: geometric lower bound (line 3826).
* PolygonArmSource.even_upper and odd_upper: feasible constructions (4936–4960).
* PolygonRowHeight.even_height and odd_height: exact heights for n=2(k+1) and n=2k+1, k>=4 (4982–5002). Their LowerAt premise is supplied by odd_lower, as in PolygonSolved.lowerAt.
* PolygonSmallSite.site3 through site8: remaining cases (5343–5468).

Existence of a lexicographically least optimum follows from the feasible constructions and well-ordering of natural heights: shift an optimal tuple so its minimum is 1 and choose the lexicographically first tuple in the resulting finite box. Vertical translation gives a(n)=H(n)+1. Substituting t=m-2 in F_closed gives the formula. Dividing by n^2 and using m=n/2+O(1) gives the limit.

## Sources and verification status

- [Pinned accepted Lean development](https://github.com/lefttosolve2/open-math-agents/blob/63f9b9ae0b6d0ef3906720dc802c693cc8294d67/proofs/oeis-a285521.lean)
- [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/63f9b9ae0b6d0ef3906720dc802c693cc8294d67/statements/oeis-a285521.lean)
- [Merged PR #199524](https://github.com/lefttosolve2/open-math-agents/pull/199524), merged 2026-12-11.
- [Peter Kagey, Problem 5](https://peterkagey.com/problems/005/)
- [OEIS A285521](https://oeis.org/A285521)

The accepted development proves the registered three-part A285521 statement and contains the height lemmas used above. The displayed formula and limit are derived consequences; a standalone Lean wrapper for both has not yet been compiled separately. This note is a proof map, not a self-contained reconstruction of all geometric lemmas. Priority and novelty have not been established by a comprehensive literature review.

AI disclosure: the original PR identifies Codex and GPT-6 as the proof-development tools and credits Peter Kagey for the problem and Air-crypto's reduction R1 for the adapted small-case chord test. This announcement was prepared with ChatGPT assistance. The human contributor must review the exposition and attribution before submitting it to an academic venue.
