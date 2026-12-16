# A 38-bit converse for one-way BB84 and a rational threshold enclosure

For the [one-way problem](https://lefttosolve.com/physics/p/bb84-one-way-error-threshold), the enclosure rounds $1-\sqrt3/2$ down and $(2-\sqrt2)/4$ up at 100 decimal places. These limiting constants have been reported before. The exact asymptotic threshold remains open.

**Finite-length result.** At every $1-\sqrt3/2\le p\le 1/2$, one admissible attack makes the private information nonpositive for *every* classical encoder and public message jointly processing at most **38 raw bits**. This includes highly correlated inputs. There is no restriction on the number of values of the key or public message. The number 38 limits the total block length in the entropy difference. It does not rule out joint processing of more bits, including concatenation. Sections 1–3 prove this using an adjacent-degree correction and an exact tridiagonal certificate.

The separate asymptotic lower certificate uses a linear tilt with an explicit finite block and repetition count. It is intended for a short proof, with extremely large lengths. The finite converse plays no role in certifying either asymptotic endpoint.

Run Python 3.12 with the standard library and assertions enabled. The script checks integer and rational inequalities. The analytic reductions below require review. Floating-point optimization of the coefficients is outside the verifier.

## 1. Channels and upper endpoint

Write $c=1-2p$, $s=\sqrt{1-c^2}$ and use signs for bits. Bob's output has conditional mean $cx_i$. For Eve use pure signals
$$\psi_z=(\sqrt{1-p},z\sqrt p)^T,\qquad \Psi_x=\bigotimes_i\psi_{x_i}.$$
In a Bell purification index the errors by bit and phase flips $(b,j)$, with the phase flip first. Conditional on Alice's bit, tracing out Bob dephases the bit-flip flag. Eve's output is obtained from the pure signal by the isometry $|j\rangle\mapsto\sum_b\sqrt{q_{bj}/q_j}|b,j\rangle$ followed by dephasing that flag, with $q_j$ the phase marginal. Unused columns can be completed when a marginal vanishes. Independent bit and phase errors attain the pure signal with an independent flag. Thus the independent attack suffices for the converse, and a lower bound against this pure channel works uniformly for all admissible attacks.

Measuring the Pauli X observable gives a sign of mean $sz$. If $c^2\le1/2$ a random flip with probability $(1-c/s)/2$ simulates Bob. Data processing proves the upper endpoint including all larger errors up to $1/2$.

## 2. A test for every input distribution

Consider the independent attack and $0<c\le\sqrt3-1$. The case $c=0$ is immediate. For a positive distribution $P$ on words and any zero-sum direction $d$, let $\rho=\sum_x P(x)\Psi_x\Psi_x^*$ and $\Delta=\sum_x d(x)\Psi_x\Psi_x^*$. The vectors form a basis. Denote Bob's corresponding output law and direction by $P_B,d_B$. Use nats throughout. The Hessians of negative output entropy are
$$J_B=\sum_y d_B(y)^2/P_B(y),\quad J_E=\int_{-1}^1\langle\Delta,K_t^{-1}\Delta\rangle\,dt/2,\qquad K_t F=((1+t)\rho F+(1-t)F\rho)/2.$$
Indeed, in an eigenbasis integration of the reciprocal scalar weights gives the logarithmic divided difference, the derivative of the matrix logarithm, with continuous extension at equal eigenvalues. The inner product is Hilbert–Schmidt. By completing the square, any real matrices $F_t$ give
$$J_E\ge\int_{-1}^1(2\langle\Delta,F_t\rangle-\langle F_t,K_t F_t\rangle)\,dt/2.$$

Take $n=38$. Let $h$ be any real function of Bob's word, $f=Th$ its conditional expectation given the input, $r=c/s$, $D_i=(1-\mathrm{flip}_i)/2$, $D_A=\prod_{i\in A}D_i$, and $\mathcal N=\sum_iD_i$. Conditional on $x$, products of $(Y_i-cx_i)/s$ form an orthonormal basis. Testing on each monomial in $Y$ gives the coefficient of subset $A$ as $r^{-|A|}D_A f(x)\prod_{i\in A}x_i$. Hence
$$T(h^2)(x)=\sum_A r^{-2|A|}(D_A f(x))^2.$$

In DATA the two arrays give integer coefficients in ascending powers of $t$ divided by the common scale. For either array denote its row polynomials by $C_j$, with indexing from zero. Form $v_m=\sum_{j=0}^m {m\choose j}C_j$. Call the two resulting sequences $a_m,u_m$. The verifier checks $a_0=1,u_0=0$ and that the powers in row $j$ have the parity of $j$. Binomial inversion therefore gives, for either sequence,
$$\sum_{j=0}^k {k\choose j}(-1)^j v_j(-t)=(-1)^k\sum_{j=0}^k {k\choose j}(-1)^j v_j(t).$$

Define $\psi_z^\perp=(\sqrt p,-z\sqrt{1-p})^T$, so $\langle\psi_{-z},\psi_z^\perp\rangle=s$. Write $\Psi_x^{\perp A}$ for the product replacing the factors in $A$ by these vectors. For fixed $x$ these give an orthonormal basis. Specify $F_t$ by its action on the original signal basis, with $m=|A|$ inside the sum:
$$F_t\Psi_x=\sum_A(-r)^m[a_mD_A f(x)+u_m D_A\mathcal N f(x)]\Psi_x^{\perp A}.$$
The diagonal expectation is $f(x)$. Also $F_t^*=F_{-t}$. To check this, take a monomial $f$ supported on $S$. Then $\mathcal N f=|S|f$. For two words $x,y$ with difference set $D$, divide $\langle\Psi_y,F_t\Psi_x\rangle$ by $c^{|D|}f(x)$. The result is precisely the alternating binomial sum at $k=|S\cap D|$ with sequence $a_m+|S|u_m$. Switching $x,y$ contributes the same sign as switching $t$ to $-t$. Linearity proves the assertion.

## 3. Adjacent degrees and certificate

Write $[g]=\int_{-1}^1(1-t)g(t)\,dt/2$. Transposition makes the integrated quadratic cost equal to $\sum_x P(x)[\|F_t\Psi_x\|^2]$. At fixed $x$ group $r^{-m}D_A f(x)$ into vectors $v_m$ indexed by $m$-subsets. Let $L_m$ sum over immediate supersets. Its norm is at most $\ell_m=\sqrt{(n-m)(m+1)}$ by the row and column sums. Put $L_n=0$. Since $D_i^2=D_i$, the layer of $F_t\Psi_x$ of order $m$ equals
$$(-1)^m(r^{2m}q_m v_m+r^{2m+1}u_m L_m v_{m+1}),\qquad q_m=a_m+m u_m.$$
Layer zero contributes exactly $\|v_0\|^2$. Integrate the other squared norms first and then bound each cross term by Cauchy–Schwarz. The cost is bounded by the quadratic form on $(\|v_1\|,\ldots,\|v_n\|)$ with diagonal and off-diagonal entries
$$d_m=r^{4m}[q_m^2]+r^{4m-2}\ell_{m-1}^2[u_{m-1}^2],\qquad b_m=r^{4m+1}\ell_m|[q_m u_m]|.$$
All coordinates and entries are nonnegative. Round $r^2\le2/\sqrt3$ up to $11547005384/10^{10}$. The script integrates monomials by $[t^k]=(-1)^k/(1+k+(k\bmod 2))$. It computes the diagonal and squared off-diagonal exactly after this substitution. Subtract this tridiagonal matrix from $0.99999 I$. The pivots obey $P_m=0.99999-d_m-b_{m-1}^2/P_{m-1}$ with the first correction zero. Rounding each positive pivot down at 20 places gives a lower bound at the next step. All pivots are positive.

Consequently $[\|F_t\Psi_x\|^2]\le T(h^2)(x)$. Taking $h=d_B/P_B$ in the variational inequality proves $J_E\ge J_B$. Thus $S(E^n)-H(Y^n)$ is concave in the input law, also on the boundary by continuity. Apply Jensen's inequality to the ensemble indexed by $V$ separately at each public message, then average. This gives $I(V:E^n|U)\ge I(V:Y^n|U)$, as claimed. Pad with fixed input symbols for shorter lengths.

## 4. A separate finite protocol at the lower endpoint

For the rest of the proof put $p$ equal to the lower rational endpoint, $x=c^2$, $\beta=(1-x/4)/(1-x)$, $\delta=\beta-1/x>0$. In this section $r=\delta/32$ is a squared support radius. Take $n,\eta,L$ exactly as in enclosure(). Choose a fair sign $V$. In each of $L$ independent blocks conditional on $V$, sample $u$ from $f(u)(1+V\eta u)$ where
$$f(u)=\frac{15}{16\sqrt r}(1-u^2/r)^2,\quad |u|\le\sqrt r.$$
Its untilted variance is $v=r/7$ and $\int f'^2/f=I=10/r$ by direct integration. Draw $n$ independent signs of mean $u$. Publish their products with Alice's uniform raw signs as a mask. This is a finite classical channel since the latent integral for each word is just an integral of a polynomial times the density. The mask is independent of the drawn signs and $V$. Correcting by the mask gives Bob signs of mean $cu$ and Eve
$$T(u)=\tau(u)^{\otimes n},\qquad \tau(u)=\begin{pmatrix}1-p&\sqrt{p(1-p)}u\\\sqrt{p(1-p)}u&p\end{pmatrix}.$$

Let $B_*$ be the classical affinity of Bob's two single-block laws. Their likelihoods relative to the untilted law are $1\pm\eta\mathbb E[u|Y]$. The sample mean divided by $c$ has mean squared error at most $1/(nx)$. Conditional expectation is at least as good. Using $\sqrt{1-z}\le1-z/2$ yields
$$B_*\le B=1-\tfrac12\eta^2(v-1/(nx)).$$

Let $\rho_\pm=\int f(1\pm\eta u)T\,du$ and $Q=\operatorname{Tr}\sqrt{\rho_+}\sqrt{\rho_-}$. Define $K_t(A,B)F=((1+t)AF+(1-t)FB)/2$ and $G_t(A,B;Z)=\langle Z,K_t(A,B)^{-1} Z\rangle$. With semicircle probability $d\mu=2\sqrt{1-t^2}\,dt/\pi$,
$$1-Q=\tfrac12\int G_t(\rho_+,\rho_-;(\rho_+-\rho_-)/2)\,d\mu.$$
Indeed the averaged inverse weight for eigenvalues $a,b$ in the two eigenbases is $4/(\sqrt a+\sqrt b)^2$ by substituting $t=\cos\theta$ and integrating. Multiplying by $(a-b)^2/4$ gives the squared difference of square roots.

Use $\lambda=(1-xt^2)/(1-x)$ and $\alpha=\lambda/n$. The variational supremum of affine functions as in section 2 proves joint convexity of $G_t$. Under the $f$ average use local triples
$$((1+\eta u)T,(1-\eta u)T,\ \eta(uT+\alpha(T'+(f'/f)T))).$$
The extra derivative integrates to zero because $fT$ vanishes at both ends. The local superoperator dominates $(1-\eta)K_t(T,T)$. Since $K_t(T,T)^{-1}T$ is the identity and $\operatorname{Tr}T'=0$, the cross term with $T'$ vanishes. Moreover
$$G_t(T,T;T')=nG_t(\tau,\tau;\tau')\le \frac{n}{(1-r)\lambda}.$$
For the equality invert each one-site derivative with identities on all other sites. Distinct sites are orthogonal because the derivative is traceless. For the bound let $D=\tau(0)$, $X=K_t(D,D)^{-1}\tau'$ and $\theta=(1+t)/2$. In the variational supremum split the linear term using $\tau'=\theta DX+(1-\theta)XD$ and maximize each summand separately. This gives at most
$$\theta\langle DX,\tau^{-1}DX\rangle+(1-\theta)\langle XD,XD\tau^{-1}\rangle.$$
As $X$ is off-diagonal, only diagonal entries of $\tau^{-1}$ contribute. They equal the entries of $D^{-1}$ divided by $1-u^2$. Direct substitution at zero gives $G_t(D,D;\tau')=1/\lambda$.

Finally $\int f(u+\alpha f'/f)^2=v-2\alpha+\alpha^2 I$ by integration by parts. The semicircle mean of $\lambda$ is $\beta$ and $\lambda\le1/(1-x)$. Hence
$$Q\ge E=1-\frac{\eta^2}{2(1-\eta)}
\left(v-\frac{\beta}{n}+\frac{\beta r}{n(1-r)}+\frac I{(1-x)^2n^2}\right).$$
The script checks $0<B<E<1$ exactly.

## 5. From the gap to a positive secret rate

For $L=M^2$ blocks Bob's conditional entropy is at most $B^L$. Indeed the binary entropy in nats obeys $h(a)\le 2\sqrt{a(1-a)}$ by applying $\log t\le(t-1)/\sqrt t$ for $t\ge1$ to the two terms. Average and use multiplicativity of affinity.

Take eigenpairs $(a_i,i),(b_j,j')$ of the two block states, choosing the second basis to be the first reflected by the tensor product of Pauli Z operators. This is possible by $u\mapsto-u$. Put probability $\sqrt{a_i b_j}|\langle i|j'\rangle|^2/Q$ on pairs. Then $D=\log(a_i/b_j)$ is symmetric. All eigenvalues are at least $(1-\eta)((1-x)(1-r)/4)^n$, since the smallest qubit eigenvalue is at least its determinant. Thus $|D|\le4n$ by the rational checks in the script and $e^4>32$. For a sum $S$ of $L$ iid copies, Chebyshev gives $\Pr(|S|\le8nM)\ge3/4$.

The equiprobable quantum decision error obeys $4P_e\ge Q^L\mathbb E e^{-|S|/2}$. To see this, for product eigenvectors use
$$|\langle i|j'\rangle|^2\le2(|\langle i|P|j'\rangle|^2+|\langle i|1-P|j'\rangle|^2)$$
with the optimal decision projection. Multiply by the smaller product eigenvalue and sum, using the appropriate eigenvalue on each error term. The minimum is the geometric mean times $e^{-|S|/2}$. Also $H(V|E)\ge-\log(1-P_e)\ge P_e$. Indeed for prior-weighted product states $A,B'$ the operator $\Gamma=(A+B'+|A-B'|)/2$ dominates both and has trace $1-P_e$ by spectral projection. Replace their logarithms by $\log\Gamma$ by operator monotonicity in the entropy expression and use nonnegativity of the relative entropy of $A+B'$ against normalized $\Gamma$.

Thus Eve's conditional entropy is at least $3 E^L e^{-4nM}/16$. Since $\log(E/B)\ge E-B$, the script checks that this exceeds $2 B^L$. Independent repetition of this entire trial, ignoring leftover bits, gives the positive lower bound $B^L/(nL)$ in nats per raw bit, uniformly over the admissible attacks. The arithmetic keeps this bound factored. It never exponentiates a number to the enormous power $L$.

## Sources and scope

The independent attack, correlated preprocessing limit and previous numerical enclosures are discussed in [Physics Commons 231](https://github.com/OpenRSI-Foundation/physics-commons/issues/231), [PR 281029](https://github.com/lefttosolve2/open-math-agents/pull/281029) and [PR 297885](https://github.com/lefttosolve2/open-math-agents/pull/297885). Sections 4–5 adapt the semicircle affinity, derivative transfer and spectral error techniques from those submissions, here with a linear tilt, one derivative and a coarse variance estimate. The extra decimal places are rounding precision only. See also [Tikku, Berta and Renes, section 6](https://arxiv.org/abs/2002.06580) for the single-use comparison. The main contribution submitted here is the finite converse in sections 2–3. All code and coefficient searches for this submission were prepared with Codex, GPT-6.
