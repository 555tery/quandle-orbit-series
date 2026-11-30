# Mathematical results index

Snapshot: 2026-11-30 · [All public issues](https://github.com/555tery/quandle-orbit-series/issues)

This is a navigation index of recorded statements, **not** a collection of proofs or an independent certification of correctness or priority. Each stable ID identifies a result, not a claim of novelty. Follow the linked proof for exact definitions, hypotheses, conventions, dependencies and limitations. "Repository proof" means a proof is recorded in the repository; it does not imply independent expert review. "External proof report" means the external author reports a proof or formal verification; it does not imply a local kernel replay. Literature results are deliberately separated from original deductions. Partial theorems do not close the parent question.

## Contents

- [Quandles, racks and free biquandles](#quandles-racks-and-free-biquandles)
- [Groups, braces and operator series](#groups-braces-and-operator-series)
- [Braid groups and representations](#braid-groups-and-representations)
- [Combinatorics, Burnside groups, graphs and analysis](#combinatorics-burnside-groups-graphs-and-analysis)
- [External applications and acknowledgements](#external-applications-and-acknowledgements)
- [Results from earlier literature](#results-from-earlier-literature)
- [Issue coverage and research-log navigation](#issue-coverage-and-research-log-navigation)

## Quandles, racks and free biquandles

| ID | Issue | Statement | Evidence status | Proof / source |
|---|---|---|---|---|
| Q-01 | [#13](https://github.com/555tery/quandle-orbit-series/issues/13) | Pointwise extension bound: for a surjective quandle homomorphism π:Q→B, d_Q(x) ≤ d_B(π(x)) + d_{π⁻¹(π(x))}(x); equality is attainable for every pair of finite nonnegative depths. Thus OS is extension-closed, whereas OS_ω is not (the negative example uses BCNW's known disjoint-sum construction). | Manuscript + repository proof | [English manuscript](question-5-7/q57_preprint_en.pdf) · [resolution](https://github.com/555tery/quandle-orbit-series/issues/13#issuecomment-7133275330) |
| Q-02 | [#14](https://github.com/555tery/quandle-orbit-series/issues/14) | Both proposed uniform bounds in BCNW Question 5.25 fail for finite quandles: j is unbounded at k=2, and i is unbounded at j=2. The second family realizes (k,j,i)=(2,2,m) for every m≥2. | Manuscript + repository proof | [English manuscript](question-5-25/q525_preprint_en.pdf) · [elementary alternative](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7184606635) · [final audit](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7186068631) |
| Q-03 | [#55](https://github.com/555tery/quandle-orbit-series/issues/55) | The associated quandle of a free strong biquandle on any nonempty generating set is free; hence the BNS conjecture holds in that category. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/55#issuecomment-7187797953) |
| Q-04 | [#64](https://github.com/555tery/quandle-orbit-series/issues/64) | An explicit free strong biquandle on any nonempty set is obtained from a free permutation table, two ordinary free groups and a bijective cocycle; its associated quandle is the union of basis conjugacy classes. For finite generators, equality of biquandle terms is decidable. | Manuscript + repository proof | [PDF](problem-28a/free-biquandle.pdf) · [final audit](https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7167769804) |
| Q-05 | [#65](https://github.com/555tery/quandle-orbit-series/issues/65) | The fundamental strong biquandle of a virtual link admits a geometric surface-cover / path-Wirtinger model compatible with stable surface equivalence; this is the standard strong-switch interpretation of Problem 28B, not a result for arbitrary weak biquandles. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/65#issuecomment-7181506327) |
| Q-06 | [#66](https://github.com/555tery/quandle-orbit-series/issues/66) | The free partial biquandle on nonempty X exists for ordinary domain-preserving morphisms: carrier X×ℤ, kink k(x,n)=(x,n+1), switch domain {(a,k(a))}, switch equal to the identity there. Other morphism conventions are addressed separately. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/66#issuecomment-7182056715) |
| Q-07 | [#1](https://github.com/555tery/quandle-orbit-series/issues/1) | For a profinite quandle, closed orbit depth equals the supremum of finite-quotient orbit depths; the pointwise extension bound holds for closed depth. The closed orbit series stabilizes by ω, and Alex(ℤ₂,−1) attains ω. Algebraic connectedness and full reconstruction are not established. | Partial analytical result / candidate audit | [proof note](https://github.com/555tery/quandle-orbit-series/issues/1#issuecomment-7129936084) · [ω statement](https://github.com/555tery/quandle-orbit-series/issues/1) |
| Q-08 | [#3](https://github.com/555tery/quandle-orbit-series/issues/3) | For G=UT_(m+1)(F_p), the union of conjugacy classes of adjacent transvections is a quandle of size mp^(m−1) with profile (2,2,m), inner group G/Z(G); it is involutory when p=2. | Supporting analytical construction | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/3#issuecomment-7129937306) |
| Q-09 | [#5](https://github.com/555tery/quandle-orbit-series/issues/5) | For a rack X and its quandle reflection X^q, d_X(x)=d_(X^q)([x]); the rack extension inequality uses the full inverse image of the base kink orbit, not the ordinary point fibre. | Supporting analytical result | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/5#issuecomment-7129938741) |
| Q-10 | [#14](https://github.com/555tery/quandle-orbit-series/issues/14) | For the elementary 3×3 matrix family over F₂[t₁,…,t_n]/(t_i²), let P_r be the Pell numbers. The exact trivialization depth is j=min{r≥1:2P_r>n}, with k=2 for n≥2 and \|Q\|=2^[4(2^n−1)]. With N_n(l)=Σ_{i=l}^n binom(n,i), \|S_r\|=2^[N_n(c_r)+2N_n(b_r)+N_n(d_r)], where b_r=P_(r+1), c_r=P_(r+1)+P_r, d₀=1 and d_r=2P_r for r≥1. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7184606635) |

## Groups, braces and operator series

| ID | Issue | Statement | Evidence status | Proof / source |
|---|---|---|---|---|
| G-01 | [#13](https://github.com/555tery/quandle-orbit-series/issues/13) | For an automorphism φ of L and φ-invariant normal N, put D_0=L, R_0=N, D_(i+1)=[D_i,φ], R_(i+1)=[R_i,φ]. If the quotient series stabilizes at r and the N-series at s, then the L-series stabilizes by r+s. | Repository proof | [operator-series proof](https://github.com/555tery/quandle-orbit-series/issues/13#issuecomment-7133275330) · [October manuscript](https://github.com/555tery/quandle-orbit-series/tree/42036b2d9c0aef3e21a6b68d9739bc1049919c0a/question-5-7) |
| G-02 | [#2](https://github.com/555tery/quandle-orbit-series/issues/2) | For T_0=G, T_(i+1)=⟨H^(T_i)⟩ and D_(i+1)=[D_i,H], T_i=D_iH. A finite stable term is the least finite-defect subnormal subgroup containing H; the normal-closure tower extension bound is developed in the same note. | Supporting analytical result | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/2#issuecomment-7129936689) |
| G-03 | [#6](https://github.com/555tery/quandle-orbit-series/issues/6) | For an endomorphism monoid A preserving N◁G, if [G/N,A]=G/N, the operator series D_i=[G,{}_i A], R_i=[N,{}_i A] satisfy D_i=R_iD_j for j≥i. Compact-group variants are recorded separately in the same proof. | Supporting analytical result | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/6#issuecomment-7129939304) |
| G-04 | [#7](https://github.com/555tery/quandle-orbit-series/issues/7) | If G has finite derived length d≥2 and x is left n-Engel, then the subgroup operator series D_(i+1)=[D_i,x] satisfies D_(n(d−1))=1. | Supporting analytical result | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/7#issuecomment-7129939868) |
| G-05 | [#8](https://github.com/555tery/quandle-orbit-series/issues/8) | GN Problem 2 is false in the unrestricted inner-automorphism formulation: the descending intersection of twisted identity-class subgroups need not be trivial; an explicit rational 3×3 matrix counterexample is given. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/8#issuecomment-7193594274) |
| G-06 | [#9](https://github.com/555tery/quandle-orbit-series/issues/9) | Every flat group generated by at most two elements is nilpotent (in particular residually nilpotent). The general finitely generated case of GN Problem 4 remains open. | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7145847161) |
| G-07 | [#9](https://github.com/555tery/quandle-orbit-series/issues/9) | For a flat quotient Q=F/R and central extension with transgression τ:H₂(Q,ℤ)→A, flatness is equivalent to τ(S_q)=τ(T_q) for every q≠1, where S_q and T_q are the generated and single central commutator images defined in the proof. | Partial structural theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139126578) |
| G-08 | [#10](https://github.com/555tery/quandle-orbit-series/issues/10) | In the two-generator flat class, W_k(2)=1 for k≥4; a purely analytical finite 2-group argument replaces the earlier exhaustive exclusion. For finite 2-generated flat 2-groups with \|γ₂/γ₃\|=2, γ₄=1 and (G′)²=1. | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7145842166) |
| G-09 | [#10](https://github.com/555tery/quandle-orbit-series/issues/10) | For every prime p≥5 there exists a 3-generated flat group of order p⁹, exponent p, nilpotency class 4 and derived length 3; thus flatness does not imply metabelianity. | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152663221) |
| G-10 | [#10](https://github.com/555tery/quandle-orbit-series/issues/10) | For fixed k≥4, r=k−1, the maximal weight-k width in the finite regular-affine metabelian Lazard subclass is asymptotic to ((r−1)!)^(r/(r−1))/(2r!) · n^(r/(r−1)). In the unrestricted class W₄(n)≥n²/99−O(n). The global upper exponent remains open. | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7158769675) |
| G-11 | [#10](https://github.com/555tery/quandle-orbit-series/issues/10) | Actual word width need not be detected by finite quotients; a nonprincipal-ideal construction gives examples with identical profinite completions. Local-global failure also occurs in finitely generated torsion-free flat groups for weights k≥4. | Partial theorem | [width and completion](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152943996) · [local-global](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152885078) |
| G-12 | [#15](https://github.com/555tery/quandle-orbit-series/issues/15) | Ercan–Güloğlu Conjecture 6.1 is false: there is an abelian-additive brace of order 96 whose stable left-series term is not an ideal. More generally the modular semidirect product V⋊P has B^k=I^(k−1)V×P under the stated hypotheses. | Repository proof | [counterexample](https://github.com/555tery/quandle-orbit-series/issues/15#issuecomment-7133020289) · [general mechanism](https://github.com/555tery/quandle-orbit-series/issues/15#issuecomment-7132246473) |
| G-13 | [#16](https://github.com/555tery/quandle-orbit-series/issues/16) | The same order-96 brace refutes Remark 7.9: its second left-nilpotent residual is not an ideal of the original brace. In the module construction R_n(B)=I^nV×P. | Repository proof; same construction as G-12 | [counterexample](https://github.com/555tery/quandle-orbit-series/issues/16#issuecomment-7133020948) · [general formula](https://github.com/555tery/quandle-orbit-series/issues/16#issuecomment-7132247255) |
| G-14 | [#37](https://github.com/555tery/quandle-orbit-series/issues/37) | For φ∈Aut(G), H={x⁻¹φ(x)} and N=⟨H⟩, H is a subgroup iff the natural map H¹(ℤ,N)→H¹(ℤ,G) sends every class to the distinguished class (ℤ acts by φ). | Deduction from classical cohomology | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/37#issuecomment-7193416596) |
| G-15 | [#39](https://github.com/555tery/quandle-orbit-series/issues/39) | If H={x⁻¹φ(x)} is a subgroup, Z=Z(G), K={z⁻¹φ(z):z∈Z}, the natural central exact sequence is 1→(H∩Z)/K→H/K→[1]_(φ̄)→1; its kernel identifies with Fix(φ̄)/π(Fix(φ)). | Elementary deduction | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/39#issuecomment-7193676953) |
| G-16 | [#40](https://github.com/555tery/quandle-orbit-series/issues/40) | The inner twisted-class subgroup property does not imply the analogous property for commutators restricted to an arbitrary normal subgroup, even with the conjugating element in that normal subgroup. | Deduction from known affine construction | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/40#issuecomment-7193945486) |
| G-17 | [#41](https://github.com/555tery/quandle-orbit-series/issues/41) | There is a group of order 243 for which every automorphism twisted identity class is a subgroup but some endomorphism twisted identity class is not: (C₉×C₉)⋊C₃ with scalar action 4. | Repository example + known family | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/41#issuecomment-7193275412) |
| G-18 | [#54](https://github.com/555tery/quandle-orbit-series/issues/54) | For finitely generated residually finite groups, conjectures R and S are equivalent; the center quotient remains residually finite. Neither conjecture is solved by this reduction. | Supporting deduction | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/54#issuecomment-7132493206) |
| G-19 | [#62](https://github.com/555tery/quandle-orbit-series/issues/62) | The affine group in GN arXiv:1705.06842v1 Example 2 is not residually nilpotent: γ_n(G)=A≅F(T)^+ for all n≥2. The journal-version wording was not verified. | Literature correction | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/62) |
| G-20 | [#73](https://github.com/555tery/quandle-orbit-series/issues/73) | For a finite extension 1→A→G→H→1 with abelian A and section cocycle α, k(G)=\|H\|⁻¹ Σ \|A/I\| over commuting h,j with α(h,j)−α(j,h)∈I=(1−h)A+(1−j)A. The prescribed-prime realization problem remains open. | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271832603) |

## Braid groups and representations

| ID | Issue | Statement | Evidence status | Proof / source |
|---|---|---|---|---|
| B-01 | [#21](https://github.com/555tery/quandle-orbit-series/issues/21) | The standard embedding Qnd→Bqnd (x under* y=x*y, x over* y=x) has a left adjoint and no right adjoint. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/21#issuecomment-7191514954) |
| B-02 | [#22](https://github.com/555tery/quandle-orbit-series/issues/22) | The associated-quandle functor Bqnd→Qnd has a left adjoint (attributed to Ishikawa) and no right adjoint (elementary three-element obstruction). | Known result + repository obstruction | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/22#issuecomment-7191832617) |
| B-03 | [#29](https://github.com/555tery/quandle-orbit-series/issues/29) | The equal-parameter extended Artin family is never faithful for n≥3; for n=2 it is faithful exactly when k∉{0,−1}. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/29#issuecomment-7161363295) |
| B-04 | [#30](https://github.com/555tery/quandle-orbit-series/issues/30) | For all integers k,l and n≥3, the defined representation Ψ_(k,l):UB_n→Aut(F_(n+1)) is not faithful. The common nontrivial kernel word is [[a,t],[b,t]], with a=(σ₁σ₂)³, b=σ₁², t=τ₁⁻¹σ₁τ₁; the published rank typo is explicitly noted. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/30#issuecomment-7161501864) |
| B-05 | [#31](https://github.com/555tery/quandle-orbit-series/issues/31) | The kernel UP_n of UB_n→S_n admits an explicit finite Reidemeister–Schreier presentation for every n, using lifts of shortest permutation words. | Classical method, explicit answer | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/31#issuecomment-7131498300) |
| B-06 | [#43](https://github.com/555tery/quandle-orbit-series/issues/43) | For n≥3, im Θ=K⋊(S_n×S_n), with K=ker(F_n^n→ℤ^n) under the sum of coordinate abelianizations; an explicit finite normal generating set for ker Θ is given in the linked proof. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/43#issuecomment-7184732697) |
| B-07 | [#44](https://github.com/555tery/quandle-orbit-series/issues/44) | For the integral flat virtual braid representation Δ, ker Δ=FVP_n′∩FH_n; the pure shear block detects abelianization. | Repository proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/44#issuecomment-7184733227) |
| B-08 | [#45](https://github.com/555tery/quandle-orbit-series/issues/45) | Explicit finite presentations of VP_n∩H_n, FVP_n∩FH_n and GVP_n∩GH_n follow from a single symmetric-group Schreier quotient with indexed generators and relations. A polynomial relation-count strengthening is only a candidate. | Classical method, explicit answer | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7187391655) |
| B-09 | [#28](https://github.com/555tery/quandle-orbit-series/issues/28) | The printed VB₃ matrices for Ψ fail the mixed relation for independent t₁,t₂; the defect is diag(t₂/t₁,t₁/t₂,1). A universal kernel obstruction is recorded in the same audit; the ill-defined unrestricted representation must not be treated as a homomorphism. | Partial correction | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/28#issuecomment-7160500508) |

## Combinatorics, Burnside groups, graphs and analysis

| ID | Issue | Statement | Evidence status | Proof / source |
|---|---|---|---|---|
| C-01 | [#78](https://github.com/555tery/quandle-orbit-series/issues/78) | For the progression-free extremal function r₃(N), the construction in step 53 gives r₃(N)≥e^(−550) N(ln N)^(1/4) exp(−C₄₂√ln N) for ln N≥1400, with C₄₂ specified by the certified geometry. This improves the effective prefactor/onset, not the asymptotic leading constant. | Partial analytical result; dependencies as in proof | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228063763) |
| C-02 | [#78](https://github.com/555tery/quandle-orbit-series/issues/78) | For b≥8 and sufficiently large dimension, two distinct complete central squared-energy shells in {0,…,b−1}^d have AP-free union iff their integer energies differ by exactly one (within the stated central window). | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228812604) |
| C-03 | [#79](https://github.com/555tery/quandle-orbit-series/issues/79) | The auxiliary group U₂ in the rank-two affine-curvature model is infinite with torsion-free derived subgroup; genuine rank-four powers survive there. This is not a proof that B(2,5) is infinite. | Partial theorem; auxiliary group only | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240395624) |
| C-04 | [#79](https://github.com/555tery/quandle-orbit-series/issues/79) | The graph-homology algorithm computes \|M(2,16)\|=2³⁷⁴ for the metabelian Burnside quotient, not for the unrestricted Burnside group. | Partial exact computation | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241188122) |
| C-05 | [#80](https://github.com/555tery/quandle-orbit-series/issues/80) | An exact exponent-eight formula for every generator rank b is f(b,2,3)=(b−1)4^b+(b−1)2^b(1+2b+binom(b,2))+2+b+19binom(b,2)+100binom(b,3)+224binom(b,4)+308binom(b,5)+274binom(b,6)+145binom(b,7)+34binom(b,8), with f=log₂\|M(b,8)\|. | Exact analytical/computational result | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259871972) |
| C-06 | [#80](https://github.com/555tery/quandle-orbit-series/issues/80) | For exponent nine, f(b,3,2)=(b²−1)3^b+1+b+27binom(b,2)+147binom(b,3)+368binom(b,4)+545binom(b,5)+484binom(b,6)+252binom(b,7)+68binom(b,8)+7binom(b,9), with f=log₃\|M(b,9)\|. This uses earlier graph, scalar and support theorems. | Exact result with stated dependencies | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260275100) |
| C-07 | [#80](https://github.com/555tery/quandle-orbit-series/issues/80) | For M_c=M(b,p^k)/γ_(c+1), k≥2 and 1≤c<p², write L=(b−1)binom(b+c−1,c−1)−binom(b+c−1,c)+1. Then log_p\|M_c\|=k(b+L) for c<p, and (k−1)(b+L)+f(b,p,1) for p≤c<p². The proof also gives the derived Smith type. This is not the general full-group formula. | Partial theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7261019892) |
| C-08 | [#83](https://github.com/555tery/quandle-orbit-series/issues/83) | For the snub-square grid, identifying codes are exactly binary configurations hitting every closed neighborhood and every symmetric difference of closed neighborhoods at distance ≤2. Counting gives density ≥2/7; stronger external bounds are recorded but not reproduced. | Supporting reduction / known bound | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/83) |
| C-09 | [#84](https://github.com/555tery/quandle-orbit-series/issues/84) | For the prime plateau D(p), adaptive grouping gives D(p)=O(p/log p), and surplus-controlled polynomial continuation gives D(p)=Ω(p/log p). The existence and value of a leading constant remain open. | Repository proofs; external Lean report in #87 | [upper](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649) · [lower](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925) |
| C-10 | [#84](https://github.com/555tery/quandle-orbit-series/issues/84) | An exact quotient-repair cost and a counterexample to the sufficiency of spectral data are established; arbitrary-column displacement-orbit repair and a multipoint chain dichotomy are developed in later logs. | Partial results | [log 22](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265651451) · [log 26](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266280991) · [log 29](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7270881701) |
| C-11 | [#93](https://github.com/555tery/quandle-orbit-series/issues/93) | For bounded connected smooth sound-soft obstacles with connected exteriors, equal single-wave far fields and a common boundary point visible from the unbounded common exterior with equal tangent planes imply equality. In particular a common supporting point or identical convex hull gives uniqueness under the stated hypotheses. | Partial theorem; not full Schiffer conjecture | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271962150) |
| C-12 | [#96](https://github.com/555tery/quandle-orbit-series/issues/96) | A finite simple vertex-transitive graph of odd prime order has exactly half its spanning subgraphs connected iff it is K₃. Including p=2 gives K₂ and K₃. The general graph-order existence question remains open. | Partial theorem; two proof approaches | [orbit/Hölder proof](https://github.com/555tery/quandle-orbit-series/issues/96) · [quandle/Pollard proof](https://github.com/555tery/quandle-orbit-series/issues/97) |
| C-13 | [#98](https://github.com/555tery/quandle-orbit-series/issues/98) | For every finite group G and inverse-closed conjugation-invariant generating set S, Cay(G,S) is fair. The convex hull of Hamiltonian-path edge-orbit counts equals the projection of the spanning-tree polytope onto inverse-paired conjugacy-class coordinates. | Partial theorem; uses Wang–Xu | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272826031) |
| C-14 | [#98](https://github.com/555tery/quandle-orbit-series/issues/98) | For every prime p, all connected undirected Cayley graphs on groups of order p³ are fair, even when S is not conjugation-invariant. | Partial theorem; arbitrary finite groups remain open | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272955346) |
| C-15 | [#98](https://github.com/555tery/quandle-orbit-series/issues/98) | For an inverse-closed block partition S=⊔O_i, assume every one-block deletion subgroup K_(J\{i}) is normal in K_J and the quotient Cayley graph generated by the remaining block image has a Hamiltonian path. Then a rational Hamiltonian-path distribution realizes proportional expected block counts; transitivity on each block's edges implies fairness. | Partial theorem; direct averaging without polymatroid theorem | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7273047828) |

## External applications and acknowledgements

| ID | Issue | Statement | Evidence status | Proof / source |
|---|---|---|---|---|
| E-01 | [#87](https://github.com/555tery/quandle-orbit-series/issues/87) | D(p)=Θ(p/log p) along primes: an external author reports full Lean and kernel replay for both strategies, crediting #84 logs 9 and 11. No local replay. | Externally reported formalization | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/87) |
| E-02 | [#88](https://github.com/555tery/quandle-orbit-series/issues/88) | Maran Conjecture 4.1 (composite mixed van der Waerden diagonal), including the six small cases, is reported proved in Lean by an external author; the shifted progression method from #84 log 7 is credited. Subsequent extremizer classifications are not attributed wholesale to this repository. | External proof report | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/88#issuecomment-7270932669) |
| E-03 | [#89](https://github.com/555tery/quandle-orbit-series/issues/89) | For sufficiently large primes p, k≥p and 0≤j<p, r_k((k−1)p+j)≥(k−1)(p−1)+floor(j(floor(log₂p)+1)/(Cp)) for an absolute C. External extension credits the adaptive grouping ingredient. | External proof report | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/89) |
| E-04 | [#90](https://github.com/555tery/quandle-orbit-series/issues/90) | For the dimension-dependent absolute-value variance constant C_d, the equiangular-line construction gives C_d≥N(d)−1=Ω(d²); a proposed upper bound is (2d+√(2^(d−1)−1))². The proposer reports external review; full generality of the upper proof still requires audit. | External acknowledgement; upper bound flagged | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/90) |
| E-05 | [#91](https://github.com/555tery/quandle-orbit-series/issues/91) | For every rational 0<t<7/4 there is a chordal nontraceable graph of toughness exactly t; in particular a chordal non-Hamiltonian graph of toughness 3/2 exists. Uses the Bauer–Broersma–Veldman theorem; external attribution recorded. | Repository deduction; externally acknowledged | [construction](https://github.com/555tery/quandle-orbit-series/issues/91) · [credit](https://github.com/555tery/quandle-orbit-series/issues/91#issuecomment-7270933233) |
| E-06 | [#92](https://github.com/555tery/quandle-orbit-series/issues/92) | For m restored sites in one residue class modulo p and a coprime step d, the exact interior repair cost is m+c_d, where c_d counts chains x→x+pd. A sufficient multi-step budget is 2m\|D\|−Σ_d \|{x∈X:x+pd∈X}\|. External proof extends the two-column ingredient. | External proof report | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/92) |
| E-07 | [#94](https://github.com/555tery/quandle-orbit-series/issues/94) | For N=pd+t, 0≤t≤pd, a hole set hits every p-term step-d window iff each residue has a central hole or a correctly ordered left/right fringe pair. If t+d≤pd, the minimum additions equal the number of defective residues D, and a repair with net increase ≤s changes ≥2D−s sites. Sharp ordered fringe matching is also proved. | External proof report | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/94) |
| E-08 | [#95](https://github.com/555tery/quandle-orbit-series/issues/95) | For prime b, p=b+g, g≥1, g²+2<b, j=g+2, N=p(p−1)+j, the nearby-prime grid needs exactly b−1 additions; the number of minimum repairs is b^(g²+2)(b+1)^(b−1−g²−2). With deletions and net increase ≤1, at least 2b−3 changes are necessary. | External proof report | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/95) |

## Results from earlier literature

These are solutions, deductions or special cases already attributed to earlier work; inclusion is not a novelty claim. Preprint and scope qualifications are retained.

| Issue | Statement | Source / audit |
|---|---|---|
| [#11](https://github.com/555tery/quandle-orbit-series/issues/11) | Arbitrarily large finite rigid biquandles exist (Tsang's skew-brace family of order 2p³ and socle-free reconstruction). | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/11#issuecomment-7132286682) |
| [#12](https://github.com/555tery/quandle-orbit-series/issues/12) | Biquandle structures on a trivial quandle are equivalent to nondegenerate cycle sets / nondegenerate involutive YBE solutions, up to isomorphism. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/12#issuecomment-7130092667) |
| [#18](https://github.com/555tery/quandle-orbit-series/issues/18) | Quandles with free abelian enveloping group are described by Darné's coset data A/H_i, A=ℤ^(I), e_i∈H_i, with Λ²A=Σ_i e_i∧H_i. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/18#issuecomment-7131231026) |
| [#19](https://github.com/555tery/quandle-orbit-series/issues/19) | All quandles with nilpotent enveloping group admit the free-nilpotent coset parametrization F/H_i, F=N_d(I), x_i∈H_i and [x_i,H_i]≤∩core_F(H_i); the construction and isomorphism conditions are recorded in the proof. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/19#issuecomment-7195020220) |
| [#20](https://github.com/555tery/quandle-orbit-series/issues/20) | Inn(R_(2n))=QInn(R_(2n)) for n>2 exactly when n=3; the index is φ(2n)/2. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/20#issuecomment-7193989515) |
| [#23](https://github.com/555tery/quandle-orbit-series/issues/23) | Semidirect products of biquandles follow from the q-cycle-set construction of Castelli–Catino–Stefanelli, Proposition 25. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/23#issuecomment-7131235138) |
| [#25](https://github.com/555tery/quandle-orbit-series/issues/25) | The finite orders outside the distinguished S_n in VB_n/VP_n′ are exactly the nonidentity permutation orders in S_n. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/25#issuecomment-7131237371) |
| [#26](https://github.com/555tery/quandle-orbit-series/issues/26) | Bieberbach subgroups of VB_n/VP_n′ have a complete invariant-lattice and complement parametrization by specializing Köhler's crystallographic subgroup construction. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/26#issuecomment-7194342459) |
| [#32](https://github.com/555tery/quandle-orbit-series/issues/32) | Both BNN Conjecture 1 clauses are false: the all-automorphism twisted-class property forces neither nilpotence nor abelianness under finite generation (Nicotera). | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/32#issuecomment-7131712635) |
| [#33](https://github.com/555tery/quandle-orbit-series/issues/33) | The centerless inner-twisted-class conjecture is false by Bludov's example, as recorded in the Kourovka archive. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/33#issuecomment-7131715085) |
| [#34](https://github.com/555tery/quandle-orbit-series/issues/34) | Structural information on descending twisted-class tower sections follows from Juriaans–Raphael's more general central-chief-factor theory; not an exhaustive isomorphism classification. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/34#issuecomment-7133402413) |
| [#35](https://github.com/555tery/quandle-orbit-series/issues/35) | Finite flat groups have no uniform nilpotency-class bound, even under the all-automorphism condition. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/35#issuecomment-7131716557) |
| [#36](https://github.com/555tery/quandle-orbit-series/issues/36) | Nonabelian abelian-by-cyclic and abelian-by-abelian groups can satisfy the twisted-class subgroup condition for every automorphism. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/36#issuecomment-7131717981) |
| [#42](https://github.com/555tery/quandle-orbit-series/issues/42) | The finite abelian-by-C_p conjecture is false for every odd prime p, by Nicotera's examples (C_(p²)×C_(p²))⋊C_p. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/42#issuecomment-7131720761) |
| [#49](https://github.com/555tery/quandle-orbit-series/issues/49) | Finite doubly homogeneous quandles are trivial or affine powers Aff(F_q^m,λI) of strictly simple affine quandles, by Bonatto. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/49#issuecomment-7132487826) |
| [#52](https://github.com/555tery/quandle-orbit-series/issues/52) | A finite skew brace with solvable additive group and nonsolvable multiplicative group exists (Di Matteo–Ferrara–Trombetti preprint). | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/52#issuecomment-7132490936) |
| [#57](https://github.com/555tery/quandle-orbit-series/issues/57) | Isomorphic fundamental quandles of oriented classical knots imply isomorphic fundamental biquandles, by Ishikawa's functorial reconstruction. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/57#issuecomment-7132495985) |
| [#58](https://github.com/555tery/quandle-orbit-series/issues/58) | The corresponding implication holds for surface knots/links by the same reconstruction. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/58#issuecomment-7132497796) |
| [#59](https://github.com/555tery/quandle-orbit-series/issues/59) | Faithfulness of Burau on B₄ is claimed in the Bharathram–Birman–Brendle 2026 preprint; the full proof was not independently audited in the repository. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/59#issuecomment-7132499484) |
| [#60](https://github.com/555tery/quandle-orbit-series/issues/60) | Faithfulness of Gassner on P₄ follows from the cited Burau preprint by specialization, conditional on that result; n≥5 is not settled. | [Proof / audit](https://github.com/555tery/quandle-orbit-series/issues/60#issuecomment-7132501143) |
| [#63](https://github.com/555tery/quandle-orbit-series/issues/63) | VB_n/VP_n′ is not Bieberbach for n≥2, since its split S_n subgroup contains torsion. This is the literal journal question, not #26. | [Issue body](https://github.com/555tery/quandle-orbit-series/issues/63) |

## Issue coverage and research-log navigation

All 95 issues returned by the public-repository issue search are listed below (pull requests and transferred/private issues are outside scope). The statement tables are a curated first-pass selection, not an exhaustive extraction of every lemma in long comments. A missing result ID means no standalone statement was promoted to the index in this pass; it does not establish absence of a proof. For long threads the expandable title-level navigation below retains links to research notes, **including drafts, experiments, and superseded arguments**, not just proofs.

| Issue | Topic | Index / scope |
|---|---|---|
| [#1](https://github.com/555tery/quandle-orbit-series/issues/1) | Byard–Cai–Jones–Vuong–Yetter §6 — construction of profinite quandles from connected pieces | Q-07 |
| [#2](https://github.com/555tery/quandle-orbit-series/issues/2) | Research: stabilization of normal-closure towers in group extensions | G-02 |
| [#3](https://github.com/555tery/quandle-orbit-series/issues/3) | Research: explicit unitriangular quandles and multipermutation levels (Question 5.25) | Q-08 |
| [#4](https://github.com/555tery/quandle-orbit-series/issues/4) | Inoue Question 2.4 (2013) — quandle cocycle invariants and Milnor invariants | Finite colouring experiment; no general theorem indexed. |
| [#5](https://github.com/555tery/quandle-orbit-series/issues/5) | Research: extend Question 5.7 to racks and derived racks of YBE solutions | Q-09 |
| [#6](https://github.com/555tery/quandle-orbit-series/issues/6) | Research: operator-series absorption in groups, modules and universal algebra | G-03 |
| [#7](https://github.com/555tery/quandle-orbit-series/issues/7) | Research: Engel groups and quantitative normal-closure depth (Question 5.25) | G-04 |
| [#8](https://github.com/555tery/quandle-orbit-series/issues/8) | Gonçalves–Nasybullov Problem 2 (2017) — intersection of twisted commutator classes | G-05 |
| [#9](https://github.com/555tery/quandle-orbit-series/issues/9) | Gonçalves–Nasybullov Problem 4 (2017) — residual nilpotence of finitely generated groups | G-06, G-07 |
| [#10](https://github.com/555tery/quandle-orbit-series/issues/10) | Gonçalves–Nasybullov Problem 1 (2017) — sharp verbal-width bounds | G-08, G-09, G-10, G-11 |
| [#11](https://github.com/555tery/quandle-orbit-series/issues/11) | Bardakov–Nasybullov–Singh Problem 5.21 (2019) — arbitrarily large rigid biquandles | Literature table |
| [#12](https://github.com/555tery/quandle-orbit-series/issues/12) | Research: Bardakov–Nasybullov–Singh Problem 4.12 — biquandle structures on trivial quandles | Literature table |
| [#13](https://github.com/555tery/quandle-orbit-series/issues/13) | BCNW Question 5.7 — extension closure of orbit-series classes | Q-01, G-01 |
| [#14](https://github.com/555tery/quandle-orbit-series/issues/14) | BCNW Question 5.25 — bounds on local reductivity, orbit depth and reductivity | Q-02, Q-10 |
| [#15](https://github.com/555tery/quandle-orbit-series/issues/15) | Ercan–Güloğlu Conjecture 6.1 — ideality of the final left-series term | G-12 |
| [#16](https://github.com/555tery/quandle-orbit-series/issues/16) | Ercan–Güloğlu Remark 7.9 — ideality of iterated left-nilpotent residuals | G-13 |
| [#17](https://github.com/555tery/quandle-orbit-series/issues/17) | Inoue Problem 2.3 (2013) — classifying link-homotopy by quandle cocycle invariants | Open target; no proof indexed. |
| [#18](https://github.com/555tery/quandle-orbit-series/issues/18) | Bardakov–Nasybullov Problem 3.5 (2019) — free abelian enveloping groups | Literature table |
| [#19](https://github.com/555tery/quandle-orbit-series/issues/19) | Bardakov–Nasybullov Problem 3.6 (2019) — nilpotent enveloping groups | Literature table |
| [#20](https://github.com/555tery/quandle-orbit-series/issues/20) | Bardakov–Nasybullov–Singh Remark 8.4 (2017) — quasi-inner automorphisms of even dihedral quandles | Literature table |
| [#21](https://github.com/555tery/quandle-orbit-series/issues/21) | Bardakov–Nasybullov–Singh Problem 2.4 (2019) — adjoint of the quandle embedding | B-01 |
| [#22](https://github.com/555tery/quandle-orbit-series/issues/22) | Bardakov–Nasybullov–Singh Problem 4.1 (2019) — adjoint of the associated-quandle functor | B-02 |
| [#23](https://github.com/555tery/quandle-orbit-series/issues/23) | Bardakov–Nasybullov–Singh Problem 4.15 (2019) — semidirect products of (bi)quandles | Literature table |
| [#24](https://github.com/555tery/quandle-orbit-series/issues/24) | Bardakov–Nasybullov Problem 1 (2020) — eliminating nontrivial virtual switches | Prior special case only; unrestricted target open. |
| [#25](https://github.com/555tery/quandle-orbit-series/issues/25) | Bardakov et al. Question 3.1 (2021) — torsion orders in virtual braid quotient | Literature table |
| [#26](https://github.com/555tery/quandle-orbit-series/issues/26) | Bardakov et al. Question 3.2 (2021 preprint) — classify Bieberbach subgroups of VB_n/VP_n′ | Literature table |
| [#27](https://github.com/555tery/quandle-orbit-series/issues/27) | Bardakov et al. Question 4.1 (2021) — minimal faithful linear dimension of VP_3 | Known decomposition / bounds, exact minimum open. |
| [#28](https://github.com/555tery/quandle-orbit-series/issues/28) | Bardakov et al. Question 4.2 (2021) — image of H_n under Psi | B-09 |
| [#29](https://github.com/555tery/quandle-orbit-series/issues/29) | Bardakov et al. Problem 5.1 (2021) — faithfulness of extended psi_{k,k} | B-03 |
| [#30](https://github.com/555tery/quandle-orbit-series/issues/30) | Bardakov et al. Problem 5.2 (2021) — faithful parameters of Psi_{k,l} | B-04 |
| [#31](https://github.com/555tery/quandle-orbit-series/issues/31) | Bardakov et al. Question 5.1 (2021) — presentation of UP_n | B-05 |
| [#32](https://github.com/555tery/quandle-orbit-series/issues/32) | BNN Conjecture 1 (2013) — nilpotence and finite-generation abelianness | Literature table |
| [#33](https://github.com/555tery/quandle-orbit-series/issues/33) | BNN Conjecture 2 (2013) — centerless groups and inner twisted classes | Literature table |
| [#34](https://github.com/555tery/quandle-orbit-series/issues/34) | BNN Question 1 (2013) — sections of descending twisted-class towers | Literature table |
| [#35](https://github.com/555tery/quandle-orbit-series/issues/35) | BNN Question 2 (2013) — class-two bound for finite groups | Literature table |
| [#36](https://github.com/555tery/quandle-orbit-series/issues/36) | BNN Question 3 (2013) — abelian-by-cyclic and abelian-by-abelian groups | Literature table |
| [#37](https://github.com/555tery/quandle-orbit-series/issues/37) | BNN Question 4 (2013) — homological criteria for twisted-class subgroup property | G-14 |
| [#38](https://github.com/555tery/quandle-orbit-series/issues/38) | BNN Question 5 (2013) — classification under endomorphism, automorphism and inner conditions | Open classification; G-09 applies, see logs. |
| [#39](https://github.com/555tery/quandle-orbit-series/issues/39) | BNN Question 6 (2013) — twisted classes and the central quotient | G-15 |
| [#40](https://github.com/555tery/quandle-orbit-series/issues/40) | BNN Question 7 (2013) — commutator sets restricted to a normal subgroup | G-16 |
| [#41](https://github.com/555tery/quandle-orbit-series/issues/41) | BNN Question 8 (2013) — automorphism versus endomorphism twisted classes | G-17 |
| [#42](https://github.com/555tery/quandle-orbit-series/issues/42) | Gonçalves–Nasybullov Problem 3 (2017) — abelianness of finite abelian-by-C_p groups | Literature table |
| [#43](https://github.com/555tery/quandle-orbit-series/issues/43) | Bardakov et al. Problem 1 (2020) — kernel of the flat virtual braid representation theta | B-06 |
| [#44](https://github.com/555tery/quandle-orbit-series/issues/44) | Bardakov et al. Problem 2 (2020) — kernel of the integral flat virtual braid representation Delta | B-07 |
| [#45](https://github.com/555tery/quandle-orbit-series/issues/45) | Bardakov et al. Problem 3 (2020) — presentations of intersections of pure and Rabenda kernels | B-08 |
| [#46](https://github.com/555tery/quandle-orbit-series/issues/46) | Nasybullov Problem 1 (2017) — finite Reidemeister numbers of GL_n and SL_n | Open target; no proof indexed. |
| [#47](https://github.com/555tery/quandle-orbit-series/issues/47) | Nasybullov Problem 2 (2017) — width of the identity twisted conjugacy class | Open target; no proof indexed. |
| [#48](https://github.com/555tery/quandle-orbit-series/issues/48) | Gonçalves–Nasybullov §1 (2018) — parametric orientable quadratic equations in free groups | Classical algorithmic decidability; explicit parameter-dependent target open. |
| [#49](https://github.com/555tery/quandle-orbit-series/issues/49) | Bardakov–Nasybullov–Singh Question 6.4 (2017) — finite quandles with doubly transitive automorphism group | Literature table |
| [#50](https://github.com/555tery/quandle-orbit-series/issues/50) | Cattabriga–Matveev–Mulazzani–Nasybullov Conjecture (2018) — complexity of closed nonorientable Seifert fibre spaces | Open target; no proof indexed. |
| [#51](https://github.com/555tery/quandle-orbit-series/issues/51) | Kourovka 19.90 — nilpotent multiplicative group and nonsolvable additive group (infinite skew braces) | Finite case known; unrestricted infinite case open. |
| [#52](https://github.com/555tery/quandle-orbit-series/issues/52) | Smoktunowicz–Vendramin conjecture / Kourovka 19.90 — finite skew braces with solvable additive group | Literature table |
| [#53](https://github.com/555tery/quandle-orbit-series/issues/53) | Fel’shtyn–Troitsky Conjecture R — R-infinity or virtual solvability | Open conjecture; equivalent reduction G-18. |
| [#54](https://github.com/555tery/quandle-orbit-series/issues/54) | Fel’shtyn–Nasybullov Conjecture S (2015) — S-infinity or virtual solvability | G-18 |
| [#55](https://github.com/555tery/quandle-orbit-series/issues/55) | Bardakov–Nasybullov–Singh §4.3 (2019) — freeness of the associated quandle of a free biquandle | Q-03 |
| [#56](https://github.com/555tery/quandle-orbit-series/issues/56) | Fenn–Jordan-Santana–Kauffman conjecture — completeness of fundamental virtual knot biquandle | Open completeness target. |
| [#57](https://github.com/555tery/quandle-orbit-series/issues/57) | BNS §1 (2019) — classical knots with equal quandles and different biquandles | Literature table |
| [#58](https://github.com/555tery/quandle-orbit-series/issues/58) | BNS §1 (2019) — surface knots with equal quandles and different biquandles | Literature table |
| [#59](https://github.com/555tery/quandle-orbit-series/issues/59) | Burau faithfulness problem for B_4 — recorded by Bardakov–Nasybullov (2019) | Literature table |
| [#60](https://github.com/555tery/quandle-orbit-series/issues/60) | Gassner faithfulness problem for P_n, n≥4 — recorded by Bardakov–Nasybullov (2019) | Literature table |
| [#61](https://github.com/555tery/quandle-orbit-series/issues/61) | Kourovka 19.7(b) — linearity of pure virtual braid groups VP_n, n≥4 | Open target; no proof indexed. |
| [#62](https://github.com/555tery/quandle-orbit-series/issues/62) | Literature correction: Gonçalves–Nasybullov (2017), Example 2 — group is not residually nilpotent | G-19 |
| [#63](https://github.com/555tery/quandle-orbit-series/issues/63) | Bardakov et al. Question 3.4 (2022 journal version) — which virtual braid quotients are Bieberbach groups? | Literature table |
| [#64](https://github.com/555tery/quandle-orbit-series/issues/64) | Fenn–Ilyutko–Kauffman–Manturov Problem 28A (2014) — explicit model of the free biquandle | Q-04 |
| [#65](https://github.com/555tery/quandle-orbit-series/issues/65) | Fenn–Ilyutko–Kauffman–Manturov Problem 28B (2014) — topological model of the fundamental biquandle | Q-05 |
| [#66](https://github.com/555tery/quandle-orbit-series/issues/66) | Fenn–Ilyutko–Kauffman–Manturov Problem 28C (2014) — existence of free partial biquandles | Q-06 |
| [#67](https://github.com/555tery/quandle-orbit-series/issues/67) | Darné §2.4 (2026 v3) — converse of residual nilpotency Proposition 2.21 | Candidate counterexample, not yet independently verified. |
| [#68](https://github.com/555tery/quandle-orbit-series/issues/68) | Darné Remark 2.22 (2026 v3) — residual nilpotency of the enveloping group | Candidate partial implication, not yet independently verified. |
| [#69](https://github.com/555tery/quandle-orbit-series/issues/69) | Darné Remark 7.31 (2026 v3) — completeness of the reduced fundamental quandle | Candidate welded-link counterexample; geometric scope unresolved; not a certified full solution. |
| [#70](https://github.com/555tery/quandle-orbit-series/issues/70) | Kourovka Notebook 8.8(a) — simplify the construction of a finitely generated noncyclic almost cyclic group | Partial Lean development and geometric research; no complete formalization asserted here. |
| [#72](https://github.com/555tery/quandle-orbit-series/issues/72) | Kourovka Notebook 8.8(b) — finitely presented noncyclic group with one conjugacy class of powers | Open formal target; no proof indexed. |
| [#73](https://github.com/555tery/quandle-orbit-series/issues/73) | Kourovka Notebook 20.51 — odd conjugacy-class counts in finite nonabelian groups | G-20 |
| [#74](https://github.com/555tery/quandle-orbit-series/issues/74) | Kourovka Notebook 1.40 — product of two normal Engel subgroups | Open formal target; no proof indexed. |
| [#75](https://github.com/555tery/quandle-orbit-series/issues/75) | Markel’s S₃ conjecture — finite groups with distinct conjugacy-class sizes | General conjecture open in issue; solvable case known. |
| [#76](https://github.com/555tery/quandle-orbit-series/issues/76) | Kourovka Notebook 1.35(c) — existence of simple pro-orderable groups | Open formal target; no proof indexed. |
| [#77](https://github.com/555tery/quandle-orbit-series/issues/77) | Kourovka Notebook 1.74 — classification of minimal topological groups | Open formal target; no proof indexed. |
| [#78](https://github.com/555tery/quandle-orbit-series/issues/78) | Research: Erdős Problem 142 via dihedral quandles and progression-free subsets | C-01, C-02 |
| [#79](https://github.com/555tery/quandle-orbit-series/issues/79) | Research: local finiteness of B(2,5) via relative commutator series and quandles | C-03, C-04 |
| [#80](https://github.com/555tery/quandle-orbit-series/issues/80) | Research: Barmak's metabelian Burnside order problem — M(2,16) and M(2,2^k) | C-05, C-06, C-07 |
| [#83](https://github.com/555tery/quandle-orbit-series/issues/83) | Research: exact identifying-code density of the snub-square grid | C-08 |
| [#84](https://github.com/555tery/quandle-orbit-series/issues/84) | Research: Maran's mixed van der Waerden conjecture and prime plateau via RH, GRH and ERH | C-09, C-10 |
| [#85](https://github.com/555tery/quandle-orbit-series/issues/85) | Open problem: Is the order type of BM4 equal to the proof-theoretic ordinal of full second-order arithmetic? | Open ordinal comparison; known well-ordering is not the target. |
| [#86](https://github.com/555tery/quandle-orbit-series/issues/86) | Open problem: PromiseBPP versus PromiseBQP — randomized classical simulation of quantum circuit acceptance | Open promise-class separation/equality; known reductions are not a solution. |
| [#87](https://github.com/555tery/quandle-orbit-series/issues/87) | External application: prime plateau D(p) = Θ(p/log p) — independently formalized two-sided strategies | E-01 |
| [#88](https://github.com/555tery/quandle-orbit-series/issues/88) | External application: Maran Conjecture 4.1 — composite mixed van der Waerden diagonal | E-02 |
| [#89](https://github.com/555tery/quandle-orbit-series/issues/89) | External application: adaptive prime-factor grouping in uniform several-point progression-free constructions | E-03 |
| [#90](https://github.com/555tery/quandle-orbit-series/issues/90) | External contribution: MathOverflow 478393 — dimension-dependent absolute-value variance constant | E-04 |
| [#91](https://github.com/555tery/quandle-orbit-series/issues/91) | External contribution: MathOverflow 504792 — chordal nontraceable graphs of prescribed rational toughness | E-05 |
| [#92](https://github.com/555tery/quandle-orbit-series/issues/92) | External application: exact multi-site and multi-step progression repair via chain decomposition | E-06 |
| [#93](https://github.com/555tery/quandle-orbit-series/issues/93) | Research: single-plane-wave uniqueness for smooth sound-soft obstacles (Schiffer problem) | C-11 |
| [#94](https://github.com/555tery/quandle-orbit-series/issues/94) | External application: physical-window defect and sharp ordered fringe matching for prime-plateau transversals | E-07 |
| [#95](https://github.com/555tery/quandle-orbit-series/issues/95) | External application: exact enumeration and edit-distance obstruction for one-exception prime grids | E-08 |
| [#96](https://github.com/555tery/quandle-orbit-series/issues/96) | Research: MathOverflow 516850 — prime-order vertex-transitive half graphs via orbit counting | C-12 |
| [#97](https://github.com/555tery/quandle-orbit-series/issues/97) | Research: half-connected graphs (MO 516850) — prime-order vertex-transitive exclusion via quandle orbits | Alternative proof of C-12. |
| [#98](https://github.com/555tery/quandle-orbit-series/issues/98) | Research: Gillibert Fair Traversal — conjugation-orbit extension to normal Cayley graphs of finite nilpotent groups | C-13, C-14, C-15 |

### Candidate results that must not be treated as established

- [#80, rank-two prime powers](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242120397): proposed closed formula for log_p|M(2,p^k)| = k p^(2k)/2 − (p^k−1)(p^k+2p)/(2(p−1)) + 3k. The source explicitly marks the integral-kernel proof as a candidate. The dyadic specialization is discussed in [log 3](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242040602); finite agreement alone is not verification of the general formula.
- [#67](https://github.com/555tery/quandle-orbit-series/issues/67), [#68](https://github.com/555tery/quandle-orbit-series/issues/68): crossed-set candidates concerning residual nilpotence; the issues require independent audit.
- [#69](https://github.com/555tery/quandle-orbit-series/issues/69#issuecomment-7258430635): reduced-quandle counterexample candidate under welded link-homotopy and global reversal; the full geometric scope requires verification.


### Detailed research-log pointers

These are original comment headings, **not independently checked theorem statements**. Consult later corrections before reusing a result.

<details>
<summary>Issue #9 — 34 comments</summary>

- [Research update: reduction to residual finiteness](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7129941079)
- [Literature recheck — remain open](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7130091887)
- [Follow-up literature audit — 24 Nov 2026](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7131748522)
- [Focused investigation of Problem 4 — reductions to central finite extensions (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7135182064)
- [Consolidated research log and new pro-p normal-kernel theorem (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136067146)
- [Further research: just-infinite pro-p quotients, effective abelianization bound, and power-centralizer obstruction](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136189659)
- [Normal-subgroup finite quotients and residual inheritance (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136532952)
- [Torsion-elimination reduction via splitting automorphisms (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136701575)
- [Rational nilpotent residual, prime spectrum and finite-width Lie reduction (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136921482)
- [Centralizer stabilization, generalized-torsion localization, and direct reduction of GN4 (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7137186747)
- [Direct GN4: single-prime power-commutator criterion and cofinal finite p-quotients of the commutator subgroup](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7137430120)
- [Direct GN4: prime-to-p residual and power centralizers in the RF quotient](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7137790542)
- [Direct GN4: power-centralizers inside a commutator subgroup and an operator-Noetherian criterion](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7138354546)
- [Direct GN4: prime-primary generalized torsion of witnesses and a local Max-ab obstruction](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7138487731)
- [Direct GN4: finite-rank normal sections and the upper center (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7138614327)
- [Direct GN4 via central Camina triples: commensurators and linear central quotients](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7138796809)
- [Direct GN4 via K(G) and toral Schur-multiplier obstruction](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7138928548)
- [Direct GN4: localization of power witnesses and deep toral homology](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139013140)
- [Direct GN4: exact Schur-multiplier criterion for flat central extensions](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139126578)
- [GN4: finite-residual reduction, finite-quotient homology criterion, and Baire saturation](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139266948)
- [Direct GN4: power-centralizer obstruction in the quotient and the divisible-residual branch](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139465888)
- [GN4: Roseblade's module theorem, soluble conjugation actions, and a Chernikov reduction for the relative-perfect residual](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139639855)
- [GN4: single-prime residual reduction and homological finite presentation](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7139803276)
- [GN4: ICC reduction, FP2 of the hypercentral quotient, radical groups, and duality of flat module orbits](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7140066243)
- [GN4: noncentral abelian-extension obstruction and faithful-action reduction over rational just-non-nilpotent bases](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7140295986)
- [GN4: localizing witnesses inside abelian FC kernels and constraints on faithful compact modules](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7141345665)
- [GN4: elementary amenable dense subgroups of flat pro-p groups and a stronger nilpotence criterion](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7142028589)
- [GN4: sharp two-generator Frattini-module bound and exclusion of 4-rank <=1](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7142161275)
- [GN4: absolute Malcev ideal-image property and a generator-dependent bound in the naturally graded case](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7142639369)
- [GN4: counterexample to associated-graded inheritance (including an actual discrete flat lattice), and ungraded bounds](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7142935190)
- [GN4: finitely normally generated subgroups of the residual with finite-rank abelianization](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7143188175)
- [GN4: Shalev power-index obstruction and minimal nonsoluble pro-p factors](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7143398258)
- [Cross-result from #10: the full two-generator case of GN Problem 4](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7145847161)
- [Cross-result from #10: explicit nonmetabelian 3-generator flat p-groups](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7152666119)

</details>

<details>
<summary>Issue #10 — 24 comments</summary>

- [Research update: a family giving verbal-width lower bounds](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7129941674)
- [Follow-up literature audit — 24 Nov 2026](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7131750570)
- [Universal improved upper bounds and a linear lower bound in the actual generator parameter](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7144250998)
- [Improved linear lower bound with leading coefficient 1/2, exact widths in the affine family, and weight-independent bounds for metabelian groups](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7144551567)
- [Literature audit: earlier general width theorems and their limits](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7144640326)
- [Unconditional cubic bound for metabelian flat groups, and a linear bound for scalar affine groups](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7144723871)
- [Consolidated progress (25 Nov 2026): sharp affine asymptotics, general bounds and two-generator case](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7145353758)
- [New result: W_k(2)=1 for every k>=4 in the full original class (finite reduction + exhaustive verification)](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7145362116)
- [New high-weight width-one theorem for metabelian flat groups with elementary abelian derived subgroup; 3-generator exceptional-ring exclusion](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7145687316)
- [Cross-link with #9: analytic two-generator theorem, rank-width reduction, and sharp cyclic-affine exponent](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7145842166)
- [Cross-link with #38: exact character-center covering reformulation, simultaneous avoidance bound, and exact Lie-word linearization](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7145953596)
- [Effective bounded-class extremal width and exact finite common-prefix extremum via Ax's theorem](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7146122363)
- [Counterexamples to lifting actual word width from the last central/Frattini layer, and exact gap between width and common-prefix number](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7151697195)
- [Sharp second-order asymptotics in the equal-characteristic scalar-affine subclass (Macaulay growth)](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152029535)
- [Mixed-characteristic affine deficit via module generators; logarithmic character-center bound in the general finite class](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152365331)
- [Integral pure-value generation: remove +1 from general Witt bound; action-ideal generator bound in the nonsplit metabelian case](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152467719)
- [Explicit NONMETABELIAN three-generator flat p-groups of order p^9, all p>=5 (symplectic central extension construction)](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152663221)
- [Integral local-global failure for weight-k word values in finitely generated torsion-free flat groups (all k>=4)](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152885078)
- [Actual maximal width is NOT detected by finite quotients: a nonprincipal-ideal construction, including identical profinite completions](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152943996)
- [Global scalar-affine upper bound floor(n/2) and uniform strict deficit, even for infinite groups with arbitrary mixed torsion](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7153037183)
- [SUPERLINEAR LOWER BOUND: the conjecture floor(n/2), and even O_k(n), are false](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7153216088)
- [Quadratic general lower bound at weight four via exterior-algebra quotients: W_4(n) >= n^2/126 - O(n)](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7153341805)
- [Exact regular-affine flatness criterion; quadratic upper in the class-two operator subclass; global split abelian-action bound](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7153469041)
- [Sharp leading asymptotic in the regular-affine metabelian subclass; improved general quadratic lower constant at k=4](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7158769675)

</details>

<details>
<summary>Issue #38 — 11 comments</summary>

- [Follow-up literature audit — 24 Nov 2026](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7131742384)
- [Rechecked Burkett–Lewis, https://doi.org/10.5802/crmath.185: finite flat groups are exactly GVZ-groups. This concerns only finite groups and only the inner automorphism condition. Nicotera 2024 (https://doi.org](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7131832301)
- [Consolidated research progress and further literature audit — 24 Nov 2026](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7133834674)
- [Further progress — chief-factor lifting, hypercentral criterion, and Malcev–Lazard linearization (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134051504)
- [Further research — arbitrary-group linear/homological characterization and two obstructions to structural classification (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134246261)
- [Further progress: classification of abelian-by-cyclic families via cocyclic braces (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134359558)
- [Focused progress on Question 5(c): hypercentral reduction, FC character theorem, and radical-ring classification (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134544011)
- [Part (c) — just-infinite reduction and a general extremal-character theorem (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134700731)
- [Part (c): finite-derived-length reduction and two-generator restrictions (24 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134916915)
- [Part (c): finite-quotient obstructions, local rank reduction, and a correction to the 2017 example](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134969029)
- [Cross-result from #10: explicit nonmetabelian 3-generator flat p-groups](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7152666548)

</details>

<details>
<summary>Issue #45 — 6 comments</summary>

- [Literature and general-theorem audit — 24 Nov 2026](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7131722393)
- [More economical finite presentations using a single symmetric-group quotient](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7182777448)
- [Exponential-size generating sets and compact split presentations (locality compression)](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7186494748)
- [Final answer to Problem 3 — explicit presentations, elementary proof](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7187391655)
- [Supplementary research log I — locality, transport, polynomial generating sets](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7187409186)
- [Supplementary research log II — candidate polynomial relation-count strengthening](https://github.com/555tery/quandle-orbit-series/issues/45#issuecomment-7187425127)

</details>

<details>
<summary>Issue #69 — 2 comments</summary>

- [Research candidate: torsion longitude generators (29 November 2026)](https://github.com/555tery/quandle-orbit-series/issues/69#issuecomment-7258355814)
- [Follow-up audit: global reversal and the scope of the counterexample (29 November 2026)](https://github.com/555tery/quandle-orbit-series/issues/69#issuecomment-7258430635)

</details>

<details>
<summary>Issue #70 — 89 comments</summary>

- [Initial research log — 2026-11-27](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211060963)
- [Source audit: Guba's original Theorem 2 — 2026-11-27](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211088878)
- [Specialize the proof to precisely 8.8(a) — 2026-11-27](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211115356)
- [Independent algebraic route: classful subgroups and a limitation of congruence extension](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211165531)
- [Independent route: compactness of finite cyclic characters and an explicit finite seed](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211210006)
- [Independent route: uniform finite obstruction to bounded-dimensional matrix witnesses](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211264526)
- [Fix one witness rather than prove an unnecessary family theorem](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211285407)
- [Verification of the fixed Guba witness against the exact statement (2026-11-27)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211302591)
- [Noncyclicity: elementary rank-two certificate and perfect prefix (2026-11-27)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211352853)
- [Survival audit: a short-conjugator failure and a relation-module alternative](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211409016)
- [Cross-check against repository results: exact quandle presentation and limitations](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211433735)
- [Quandle route: local product criterion and a concrete rank-two model](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211467276)
- [Quandle forcing: exact collapse criterion and an obstruction to embedding-only completion](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211523690)
- [Quandle homology: a fixed explicit cycle and a linear certificate for survival](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211579228)
- [Finite-dimensional reduction of the cocycle search; a checked rank-three test model](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211619494)
- [One-step survival via the new relation kernel; group-algebra criterion](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211661741)
- [Actual Guba-word certificate at rank 3, and a uniform obstruction at rank 4](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211730223)
- [Finite quandle approximations: exact local-embedding criterion and the missing finite-model property](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211771607)
- [Infinite normal-form quotient at rank 2; actual rank-3 extension test; strictness of the quandle tower](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211811497)
- [Effective normal forms without a rewriting system; simple faithful reduction](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211860247)
- [Complete alternative existence proof via cyclic HNN extensions and residualizing epimorphisms (not self-contained)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211892647)
- [Lean formalization started (conditional algebraic layer)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213164989)
- [Lean progress: actual greedy recursion (not yet compiled)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213228919)
- [Lean progress: weighted words and all-height relations; first compiler result](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213293847)
- [Lean progress: actual weight-minimal recursion and finite-ball descent](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213412949)
- [Lean progress: recursive stages versus all-rank, all-height presentations](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213456343)
- [Lean progress: positive-word weights and repair of rank-height bridge](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213534452)
- [Lean progress: explicit cube-free positive word](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213595749)
- [Lean progress: Guba's actual prefix selection and quadratic weight](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213629747)
- [Lean progress: resolvent interval lemma (property 1.9)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213694076)
- [Lean progress: discharge the extra weight bound in property 1.9](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213743288)
- [Lean verification pass](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213775518)
- [Dependency research — reusable geometry before new Lean proofs](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213934853)
- [Formalization resumed: rank-height identity → finite ribbon](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213983335)
- [Literal height words and spherical ribbon realization](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214051772)
- [Same-rank height-merger algebra and CI repairs](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214226709)
- [Minimal-period proof layer](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214285776)
- [Periodic factor bounds via Mathlib Fine–Wilf](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214454147)
- [Exact literal separator positions](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214520803)
- [Complete resolvent positions](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214555065)
- [Recovering the selected prefix from a complete resolvent](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214608927)
- [Weighted overlap of positive conjugating words](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214645365)
- [Coupled quotient/prefix recursion and repair of the overlap layer](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214711049)
- [Two-sided overlap estimate for actual active ranks](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214738049)
- [Signed height-row boundary weights and CI repair](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214784068)
- [Strict verification of accumulated apparatus (no new mathematical results)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214864499)
- [First complete local strict audit; geometry import repair](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214959531)
- [Geometry run 45975624061 successfully compiled dependencies and elaborated the entire bridge except exists_peiffer_expression at line 34: missing DecidableEq (F × I). Of the 26 axiom reports, 22 contained only ](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215054718)
- [Exact active-rank row readings after green baseline](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215464237)
- [Direct paired-side overlap](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215529081)
- [Lower-rank path replacement at a minimal period](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215586103)
- [Green direct-overlap baseline; lower-rank connectors and cyclic rotations](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215625380)
- [Exact cyclic cuts and integer powers of minimal periods](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215660987)
- [Perimeter threshold and exact final target](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215726551)
- [Minimal signed expressions and same-rank algebraic mergers](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215785026)
- [Normalize signed orientations into heights](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215885077)
- [Mandatory paranoid replay in both CI jobs](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216011695)
- [Separated-pair normalization by a block Peiffer exchange](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216072112)
- [Descending rank-profile minimality](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216119619)
- [Graded replacements modulo earlier ranks](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216248304)
- [Same-rank separated merger modulo preceding relations](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216323199)
- [Nonabelian boundary theorem for lower-rank regions](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216361606)
- [Actual connected component restriction](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216455197)
- [Exact vertex-cut intervals and separated component boundary](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216506723)
- [Two-boundary region from cuts and actual edge splicing](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216551766)
- [Construct actual two-vertex cuts and prescribe the isolated interval](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216595332)
- [Interior relations from actual rank labels](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216670353)
- [Protect lower-rank vertices throughout cuts; compilation](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216757920)
- [Canonical lower-rank regions and exclusion of singleton outlets](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216842808)
- [Direct formalization of Guba Lemma 23, pp. 258–259](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216951747)
- [Change of strategy: close the actual Guba induction obligations](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7223811904)
- [Full Guba-type direct splice (draft, CI pending)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227573827)
- [Actual direct block-pair extraction, perimeter/54 (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227683995)
- [Eliminate light blocks on BOTH sides; signed long/long alignment (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227759331)
- [Actual long/long splice and strict self-loop descent (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227872727)
- [Exact loop-cut boundary powers (draft) and latest CI repairs](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227949802)
- [Minimal unconjugated power filling: exact induction interface; CI repair](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228062634)
- [Close self-loop branch by simultaneous minimal power counterexample (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228122473)
- [General coefficient-power exterior extraction (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228198268)
- [Exterior a-power branch: literal exclusion (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228290074)
- [Arbitrary-cut cross-rank periodic overlaps (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228375919)
- [First power failure: exact localization of the no-top-cell obstruction (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228417797)
- [Mixed long–periodic overlap via shifted self-overlap (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228461952)
- [Mixed overlaps light at the larger rank, independently of side type (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228498613)
- [Refined planar charge for rank compression (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228645093)
- [CI follow-up (correction to preceding status)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228658561)
- [Compression: monogons and zero-end lower regions (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228765614)
- [CI 46071837926 subsequently finished failure. Job 140751316885 shows remaining explicit max metavariables, quotient coercion vs mk' rewriting, face simplifier unfolding and card_sdiff API errors in the Euler ch](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228773496)
- [One-end compressed region: entire opposite interval (draft)](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228814399)

</details>

<details>
<summary>Issue #73 — 7 comments</summary>

- [Research log 1 — operator-orbit spectrum, prime complements, and an obstruction to bounded complements](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271095725)
- [Research log 2 — cyclic extensions beyond abelian kernels, and the precise GRH input](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271239407)
- [Research log 3 — quandle fibre-orbit formula and a coding-theoretic construction](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271341095)
- [Research log 4 — coupled quandle/outer-operator rank enumerator and strict new examples](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271440408)
- [Research log 5 — nonuniversality at bounded rank complexity, exhaustive small spectrum, and moving-centre quandle extensions](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271531503)
- [Research log 6 — infinite separation from all bounded prime-complement abelian-kernel constructions](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271704907)
- [Research log 7 — nonsplit quandle cocycles and a pointwise divisor criterion](https://github.com/555tery/quandle-orbit-series/issues/73#issuecomment-7271832603)

</details>

<details>
<summary>Issue #78 — 57 comments</summary>

- [Research step 1 — exact signed-graph lifting criterion for dihedral extensions (k = 3)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218527206)
- [Research step 2 — focus on Erdős 142: lossless parity recursion and the dyadic obstruction](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218590519)
- [Research step 3 — unpadded Fourier density increment from odd dihedral quotients](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218645075)
- [Research step 4 — displacement-group obstruction and exact binary carry filtration](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218712152)
- [Research step 5 — reflection-operator spectrum; limitation of the bipartite-lift approach](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218798499)
- [Research step 6 — unconventional route: ordered automata and memory complexity](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218852239)
- [Research step 7 — a self-consistency obstruction to compact extremizers, and a constructive width-density tradeoff](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218892367)
- [Research step 8 — tensor rank, robust compression barriers, and exact tensor-network synthesis](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218944332)
- [Research step 9 — a different approach: binary codes, Reed–Muller degree, and Walsh sparsity](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219019733)
- [Research step 10 — target a real lower-bound improvement via certified torus-block optimization](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219098822)
- [Research step 11 — analytic optimization of the published geometry; exact peeling test](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219353368)
- [Research step 12 — actual logarithmic-factor refinement of the 2024 integer lower bound via anisotropic shells](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219464157)
- [Research step 13 — literature/priority audit (2026-11-27) and correction of the upper benchmark](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219535136)
- [Research step 14 — continuous marker constructions inspired by Hametner–Tyrrell; a certified obstruction for the original polygons](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219716678)
- [Research step 15 — geometry of numbers barrier and exact progression-energy criterion for thick shells](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219769740)
- [Research step 16 — redesigned polygons, variable-curvature potential and midpoint-dependent ellipsoids](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219983355)
- [Research step 17 — targeted public benchmark recheck and proof audit (27 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7220022897)
- [Research step 18 — verified leading-constant improvement, optimized two-dimensional block, and research checkpoint](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7224167169)
- [Research step 19 — explicit asymptotic prefactor and branch-aware progression counting](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225388287)
- [Research step 20 — band-dependent rational perspective potential](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225407188)
- [Research step 21 — exploiting endpoint-level agreement inside the ellipsoid](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225434766)
- [Research step 22 — asymmetric power-perspective potentials and exploratory 3D search](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225517322)
- [Research step 23 — correlated clipped-cube fibres in three and higher dimensions](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225623262)
- [Research step 24 — strict leading-constant improvement via nested nonconvex 3D fibres](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225739407)
- [Research step 25 — a four-dimensional recursive block with a strictly better leading constant](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225813718)
- [Research step 26 — radius-adaptive planar blocks give a stronger three-dimensional leading constant](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225887208)
- [Research step 27 — anisotropic diamonds and an extended upper band](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225941981)
- [Research step 28 — exact adaptive anisotropic volume and a bound at the limiting constant](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226018188)
- [Research step 29 — bounded gluing potentials without positive-width cuts](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226052569)
- [Research step 30 — independent planar band parameters and independent exact volume recomputation](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226156572)
- [Research step 31 — certified piecewise-linear profile LP, exact improvement, and 4D exploration](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226239964)
- [Research step 32 — concentration amplification using a product block (dimension 223)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226298169)
- [Research step 33 — affine concentration profiles; strict improvement and an iterable branch](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226413045)
- [Research step 34 — adaptive concentration centers and finer exact convolution](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226509816)
- [Research step 35 — jointly optimize the seed and concentration amplifier](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226575094)
- [Research step 36 — unbiased stochastic rounding with a second-order rigorous error](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226614977)
- [Research step 37 — radius-adaptive seed geometries, not just adaptive centers](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226681937)
- [Research step 38 — reduce amplifier dimension, reoptimize adaptive seeds, and sharpen rounding error](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226746698)
- [Research step 39 — asymmetric gauge concentration and a non-half-integer affine shift](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226793815)
- [Research step 40 — a second concentration level and parallel amplification by separating codes](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226857745)
- [Research step 41 — refined dominated mixture and exact NTT convolution at the second amplification level](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226912307)
- [Research step 42 — reoptimize the first-level geometry and reamplify; small-k obstruction for the common code reservoir](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227016875)
- [Research step 43 — change direction: weighted carry-cover reduction for the exponent, not another leading-constant optimization](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227104681)
- [Research step 44 — exponential obstruction to separable digit checks, and a nonseparable check that defeats its witness family](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227168694)
- [Research step 45 — autocorrelation APs, a cheap prime filter, and rank-weighted nonlinear carry-cover transfer](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227241158)
- [Research step 46 — adaptive partition envelopes: a constructive AP-free criterion and a quantitative obstruction](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227385112)
- [Research step 47 — finite-state carry certificates, explicit local-histogram APs, and a sparse-forbidden-window obstruction](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227537359)
- [Research step 48 — exact connected-flow criterion and a universal obstruction for complete automata](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227610426)
- [Research step 49 — replace exact AP exclusion by a quantitative progression-density profile; independent CRT filters](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227675229)
- [Research step 50 — dependent CRT filters and an entropy obstruction to binary type amplification](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227749430)
- [Research step 51 — independent numerical reconstruction of step 42 and analytic dependency audit (no new bound)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227857927)
- [Research step 52 — effective normalized gluing and explicit all-large-N bound from the step-42 geometry](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227972811)
- [Research step 53 — mixed-dimensional tensorization and local determinant estimates: explicit stronger lower bound](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228063763)
- [Structural branch S1 (after step 53) — residue-class surgery and exact extension witnesses](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228508856)
- [Structural branch S2 — exact simultaneous sphere extension by parity, including a constant fraction of any competing construction](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228670506)
- [Structural branch S3 — simultaneous extension by all isolated vertices of a thick layer (unbounded extension factor)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228782453)
- [Structural branch S4 — exact compatibility of full central spheres and a ceiling on isolated-vertex extension](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228812604)

</details>

<details>
<summary>Issue #79 — 131 comments</summary>

- [Research log 1 — literature and perfect residual kernel](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226116715)
- [Research log 2 — one normal generator and exact nonlinear rewriting](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226117375)
- [Research log 3 — Engel and quandle criteria](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226117872)
- [Research log 4 — class-two quotient calculation and finite proof obligations](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226124356)
- [Research log 5 — exact class-three and class-four quotients; obstruction to abelianity](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226186836)
- [Research log 6 — tame automorphisms and simple-factor constraints](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226279798)
- [Research log 7 — complete normal-closure filtration from HWW; explicit obstruction to 2-Engel strengthening](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226287358)
- [Research log 8 — direct proof-certificate search (negative result, not another equivalence)](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226353696)
- [Research log 9 — certified overlap search and independence of mixed norms](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226413970)
- [Research log 10 — a uniform Dehn obstruction for Engel words; dynamic and macro search](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226522443)
- [Research log 11 — exact halting formulation and complete proof search](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226550462)
- [Research log 12 — a 33-obligation halting certificate from the HWW presentation](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226597447)
- [Research log 13 — independently replayed index-125 subgroup certificate; intersections of conjugates](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226686043)
- [Research log 14 — three-generator subgroup presentation extraction and compression](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226821491)
- [Research log 15 — pivot toward infinitude; obstruction to solvable finite approximants](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226845925)
- [Research log 16 — quantitative linear obstruction to negative witnesses; LEF characterization](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226874510)
- [Research log 17 — explicit nonsolvable witness at radius 2; sharp rank-two projective obstruction at radius 3](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7226908838)
- [Research log 18 — exact augmentation stabilization in B(2,5), and a single explicit group-algebra witness](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227012666)
- [Research log 19 — exact low-degree associative consequences in characteristic five](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227094868)
- [Research log 20 — two published candidate discrepancy relations proved directly in B(2,5)](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227240714)
- [Research log 21 — one more exact dependency among the published discrepancy candidates](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227314202)
- [Research log 22 — the main 18-letter candidate is a single commutator of commutators](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227427558)
- [Research log 23 — all five discrepancy candidates as fixed-point tests for one involution](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227654263)
- [Research log 24 — perfect displacement fiber, three-generator involutory quandle and exact fixed-point factorization](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227712430)
- [Research log 25 — constraints on simple factors of the perfect residual and a conditional reduction to malnormal abelian subgroups](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227775739)
- [Research log 26 — exact palindromic automorphism orders and a surface-group kernel](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227876601)
- [Research log 27 — direct W1 certificate search, exact obstruction for a bounded family of conjugates](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7228089794)
- [Research log 28 — a finite countermodel to the entire difference-norm approach to W1](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7228181140)
- [Research log 29 — use original generator via exact Schreier relations; short positive-word theorem tested](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7228509999)
- [Research log 30 — exact finite-factor collector and two-step proof search](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7228797230)
- [Research log 31 — direct short-identity strategies: independently rebased bridges, proper subgroup compression, local replacements](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7228918942)
- [Research log 32 — global lower bound on the length of any nontrivial element of the finite residual](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229019111)
- [Research log 33 — shortest residual witness is an isometric cycle; complete symmetric radius 28 exclusion](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229138682)
- [Research log 34 — explicit infinite linear model of primitive fifth powers plus the basic commutator fifth power](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229190583)
- [Research log 35 — literature audit of D. V. Lytkina, focused on B(2,5)](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229340659)
- [Research log 36 — order-three extensions: every order-three fiber must contain infinitely many elements of orders 3 and 15](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229391235)
- [Research log 37 — S3 extension, cross-reflection cubes, and simple factors](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229444173)
- [Research log 38 — constant-basepoint orbital series of the cubic quandle, and an explicit obstruction to automatic mediality](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229565544)
- [Research log 39 — exact two-generator obstruction to the global cubic-quandle strategy](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229594402)
- [Research log 40 — explicit degree-seven obstruction to left 3-Engel property of the basic cubic generator](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229622095)
- [Research log 41 — explicit adjacent-conjugate lemma and a concrete Thue–Morse target](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229702950)
- [Research log 42 — compress the complete finite-presentation obligations using the 2025 central word](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229792260)
- [Research log 43 — correction to log42 and swap-equivariant one-generator collection](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7229855200)
- [Research log 44 — adaptive swap-eigenbasis: 25 nonautomatic one-generator collection equations](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230007511)
- [Research log 45 — adaptive swap-eigenbasis: 18 remaining one-generator collection equations](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230081134)
- [Research log 46 — 17 collection obligations; exact class-11 algebra model and last-layer obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230117513)
- [Research log 47 — exact swap-adapted basis and a fixed-lift obstruction for the h32 relation](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230178597)
- [Research log 48 — all five printed discrepancy representatives survive primitive and commutator-of-powers laws](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230221370)
- [Research log 49 — four candidates survive the entire two-block power orbit; a length-five obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230246043)
- [Research log 50 — direct norm-certificate search on the five candidates, with an exhaustive raw-length barrier](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230306480)
- [Research log 51 — faithful truncated group algebra of R(2,5); all 14 missing central coefficients computed](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230347378)
- [Research log 52 — complete positive-representative graph through length 40 for W1, using the faithful model](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230428941)
- [Research log 53 — exhaustive length-45 graph and classification of short cross-component discrepancies](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230495612)
- [Research log 54 — exact signed-subword shortcuts and completeness of the balanced positive-cut criterion](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230538707)
- [Research log 55 — monomial automorphism group of order 32, cyclic fixed quotient, and a restriction on Tarski-type simple factors](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230602071)
- [Research log 56 — repository quandle machinery: exponent-five LR2 bound, universal kei model, and a countermodel for the two shortest discrepancy tests](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230739172)
- [Research log 57 — two-point operator-kei universal property, single-basepoint norm scheme, and direct fixed-coset searches](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230816132)
- [Research log 58 — explicit bounded root tests for all nilpotent quotients and a finite cutoff for the perfect residual](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230934455)
- [Research log 59 — sparse fifth-power presentation with perfect residual: at most 100 relators](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230969845)
- [Research log 60 — one extra fifth power suffices for perfect residual, and for all finite witnesses up to a chosen bound](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7230999233)
- [Research log 61 — exact Fox-block computation: 14 short powers kill all degree-1/5 blocks and the regular degree-25 monomial family](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231108119)
- [Research log 62 — cross-field audit: central-character Fox elimination, Bruck-loop reduction, and Engel/centralizer bridge](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231179471)
- [Research log 63 — Bruck-loop central series, local commutativity certificates, and Zelmanov's actual method](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231254395)
- [Research log 64 — exact lower central series and supernilpotence of Bruck loop; normal locally finite subloop radical](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231301516)
- [Research log 65 — exact congruence commutator of the Bruck/core construction; derived length 3 and an explicit weight-seven witness](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231361241)
- [Research log 66 — mixed sign sectors normally generate the whole residual; sharp weight-12 threshold and exact commuting-pair classification](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231464949)
- [Research log 67 — two explicit Bruck defects give an exact left-2-Engel criterion; one fixed conjugate finite-range criterion](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231554125)
- [Research log 68 — relative Engel criterion on the perfect kernel; affine orbit rank 8; direct certificate search](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231607488)
- [Research log 69 — one explicit left-2-Engel element suffices: completed index-625 coset enumeration, independently replayed](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231660669)
- [Research log 70 — replace Bruck defect by ordinary third Engel word; 28-relator auxiliary certificate](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7231697562)
- [Research log 71 — explicit finite radius for a sufficient ground Engel test; exact 29-relator class-two factor](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234578179)
- [Research log 72 — direct obstruction to the perfect residual via Trofimov's bounded graph automorphisms](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234637075)
- [Research log 73 — two opposite Engel words suffice on every simple residual factor; exact index of their normal closure](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234702629)
- [Research log 74 — reverse-direction audit of logs 1–73; priorities for proving infinitude; fixed-degree commutative-ring obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234757271)
- [Research log 75 — explicit separation of the published W1 pair at root radius 5; sharp barrier to this invariant](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234824714)
- [Research log 76 — negative-direction search: permutation degree ≤15, single 5-cycle in arbitrary degree, and a uniform GL3 characteristic-five obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234865443)
- [Research log 77 — rank-independent area lower bound for the original discrepancy, by modular cyclic subword counts](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234912900)
- [Research log 78 — stop the bounded-area optimization: universal commutator-length obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234927571)
- [Research log 79 — analytic rank geometry: every diagram for W must contain a long mixed-rank overlap](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234958327)
- [Research log 80 — analytic Euclidean-period reduction of mixed-rank overlaps](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234987164)
- [Research log 81 — logical independence audit and a conditional low-complexity infinite quotient](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7235025120)
- [Research log 82 — analytic exclusion of three-long-arc configurations at four-valent rank maxima](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7235068492)
- [Research log 83 — external research audit: openai/math and Left to Solve (28 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238648244)
- [Research log 84 — close reading of OpenAI families 247 and 252; precise transfer obstructions and geometric next target](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238698742)
- [Research log 85 — Lyndon cuts exclude ALL four-arc rank maxima; phase rigidity at valence five](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238738507)
- [Research log 86 — sunflower paper close reading and a two-core curvature lemma](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238781203)
- [Research log 87 — weighted-perimeter minimality and exact elimination of synchronized five-cell stars](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238812013)
- [Research log 88 — partial-star surgery, weighted overlap shortening, rank-four classification](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238869030)
- [Research log 89 — simple planar rank-two incidence graph for strict rank-four maxima](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7238918629)
- [Research log 90 — positive-chain specialization of Cascioli–Shepherd–Tent and exact local return filter](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239001629)
- [Research log 91 — synthesis audit: uniform shell obstruction for the Tent language](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239041510)
- [Research log 92 — hidden connection of logs 5 and 90: five-symbol recovery from the class-two normal closure](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239072322)
- [Research log 93 — logarithmic repetition avoidance and robust three-arc shell exclusion](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239111230)
- [Research log 94 — literature audit of the finite residual and symbolic-dynamics alternatives](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239145583)
- [Research log 95 — further literature: periodic coding in graded diagrams and new 2026 results](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239173638)
- [Research log 96 — strategic pivot to central-power extensions and second homology](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239218629)
- [Research log 97 — literature on the persistence of the obstruction: radicals, natural profinite invariants, and derived detection](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239281046)
- [Research log 98 — mod-five acyclicity of the residual: detection degree and a proper-action obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239321644)
- [Research log 99 — literature on genuinely analytic and continuous-geometric approaches](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239409887)
- [Research log 100 — cross-audit: nonlinear stability, completion of the residual ideal, and analytic finite-stage obstructions](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239472996)
- [Research log 101 — relative-error amplification and a concrete spectral obstruction to naive kernels](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239543544)
- [Research log 102 — vector-state approximation, the nonnormal rank barrier, and a no-go for solvable residual operator models](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239590371)
- [Research log 103 — methodological audit of the November 2026 RH proof and an integral spectral cost bound](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239640323)
- [Research log 104 — original Alpöge archive audit; uniform obstruction to arithmetic towers and exact division of Laplacian determinants](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239687365)
- [Research log 105 — graph Iwasawa/Mahler comparison, uniform nilpotent-cover obstruction, and simple alternating models](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239718067)
- [Research log 106 — independent structural constraints on abelian normal sections and modular simple modules](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239875098)
- [Research log 107 — exclusion of minimal non-locally-finite residuals without infinite abelian subgroups; a fixed three-generator obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239939401)
- [Research log 108 — three infinite abelian sign sectors, a palindromic fixed subgroup outside the residual, and a bound on exceptional simple factors](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7239996340)
- [Research log 109 — audit all 108 prior comments; pivot to unrestricted B(2,5), syllabic rank and relative-picture geometry](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240097207)
- [Research log 110 — unexpected synthesis: 25-sheet Bass–Serre graph, affine matchings, exact integral cycle lattice, and direct metabelian saturation](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240188358)
- [Research log 111 — rank-two Hamiltonian relators saturate the entire class-two quotient of the derived subgroup](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240321771)
- [Research log 112 — direct affine curvature theorem: U_2 is infinite, its derived subgroup torsion-free, and EVERY genuine rank-four power survives](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240395624)
- [Research log 113 — mixed curvature: sharp local phase potentials, undistorted rank-four periodic paths, and arbitrary isolated-cell compensation](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240480891)
- [Research log 114 — cross-audit of logs 1–113: affine curvature closes the positive-chain return problem in U2, with explicit exponential growth and a mixed-diagram obstruction](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240528466)
- [Research log 115 — repetition-robust positive language and unbounded-rank isolated-cell curvature compensation (with exposed cells)](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240564241)
- [Research log 116 — planar bipartite long-contact graphs and curvature compensation for nontrivial high-cell clusters](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240782361)
- [Research log 117 — remove all long-contact simplicity assumptions; compensation for exposed clusters with repeated contacts](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240825792)
- [Research log 118 — weighted rank-layer curvature, arbitrary global rank spread, and a budget for nonconstant-syllable defects](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240873175)
- [Research log 119 — rank-sensitive contact allocation without interior affine admissibility, including arbitrary-rank exposed clusters](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240918030)
- [Research log 120 — middle-transition parity at arbitrary even ranks; uniform-rank curvature; all five historical representatives require mixed ranks](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241011193)
- [Research log 121 — restricted Burnside direction: uniform K_(n,n) homology algorithm and exact M(2,16) order 2^374](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241188122)
- [Research log 122 — audit of Zelmanov's reduction and a central graph-homology algorithm with a cyclic cohomology stopping criterion](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241221418)
- [Research log 123 — pivot to a simpler restricted Burnside proof: exact generator-support decomposition of central graph layers and a terminal certificate for exponent three in arbitrary rank](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241265691)
- [Research log 124 — full archive triage for restricted Burnside: universal norm algebra, quantitative class transfer, and exact exponent-four commuting-action benchmark](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241361769)
- [Research log 125 — face-aware finite-state curvature certificates and a six-to-one rank-four diagram surgery](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7252708274)
- [Research log 126 — selective LeftToSolve transfer audit and a colored-cover formulation of approximate Burnside representations](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7252753494)
- [Research log 127 — permutation cocycles and an explicit quantitative obstruction to almost abelian K5,5 covers](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7252818731)
- [Research log 128 — adjacent conjugate subgroups: sharp finite-order theorem without abelian hypothesis; exact extremal models](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7254084397)
- [Research log 129 — applicability audit of log128: global adjacency hypotheses are impossible](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7254144710)
- [Research log 130 — explicit universal fourth-Engel congruence and a sharp obstruction to dropping the error term](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7254244314)
- [Research log 131 — smaller exact centrality obligations and a direct nonlinear rewrite trial](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7254367170)

</details>

<details>
<summary>Issue #80 — 80 comments</summary>

- [Research log 1 — integral audit of the graph algorithm and rigorous dyadic reduction](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7241936769)
- [Research log 2 — exact first-layer recursion by integral elimination of the upper block](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7241978156)
- [Research log 3 — general Fourier-block recursion and a proof of the conjectured order formula](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242040602)
- [Research log 4 — extension to arbitrary prime powers: analytic order formula (proof candidate)](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242120397)
- [Research log 5 — arbitrary generator rank: prime-exponent formula and exact low-degree block for prime powers](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242183441)
- [Research log 6 — exact formula in every rank at exponent four; support bounds at all prime powers](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242215792)
- [Research log 7 — closed formula for the terminal norm-filtration layer in arbitrary rank and prime-power exponent](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242245952)
- [Research log 8 — exact contraction theorem for every intermediate norm layer, all b,p,k](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242317079)
- [Research log 9 — exact scalar norm index at exponent four, all ranks; penultimate dyadic layer](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242349221)
- [Research log 10 — exponential-polynomial rank theorem, sharp rank asymptotics, and homological scalar reduction](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242483252)
- [Research log 11 — bounded-support generators and constructive all-rank rational order formula](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242554334)
- [Research log 12 — explicit dominant exponential, spectral gap, and degree-p^2 rank polynomial at every prime-square exponent](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242670228)
- [Literature and methodology audit — rainbow graphs, relative relation modules, winding invariants, and integral incidence matrices](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242694417)
- [Research log 13 — explicit highest-support coefficients at exponent p^2 (not the full three-parameter formula)](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242771228)
- [Research log 14 — explicit evaluation of the remaining top power-chain class at exponent p^2](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242803910)
- [Research log 15 — change of strategy: direct integral tensor finite differences for all b,p,k](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242830440)
- [Research log 16 — digit-capacity sandwich and an obstruction to the augmentation-power shortcut](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242876336)
- [Research log 17 — explicit ramified Fourier Smith form and a provable obstruction to cyclotomic saturation](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242920958)
- [Research log 18 — exact elimination of the lower half of norm orders, in all ranks; Hjelmslev incidence connection](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243056988)
- [Research log 19 — exact exponent-lifting quotient and shifted Smith factors in arbitrary rank](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243106675)
- [Research log 20 — integral Singer-character decomposition via affine quandles, combined with the tensor and incidence methods](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243126206)
- [Research log 21 — equivariant graph contraction and an explicit digit formula for every terminal cycle character](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243171024)
- [Research log 22 — maximal scalar Smith layer, cyclotomic comparison conjecture, and explicit digit lower bound](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243249440)
- [Research log 23 — finite-rank criterion for maximal-layer equality and exact dyadic depth-three maximal layer in all ranks](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243328344)
- [Research log 24 — exact cyclotomic ranks before the first carry and the first universal carry correction](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243397661)
- [Research log 25 — exact first-jet correction to cyclotomic ranks through cutoff 4p](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243499295)
- [Research log 26 — exact numerical dataset across parameters, Smith layers, and first symbolic residual tests](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243610088)
- [Research log 27 — complete maximal group Smith layer at exponent eight, via experiments and a proved support cutoff](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243706065)
- [Research log 28 — complete scalar and first-homology formulas at exponent nine, and a uniform prime-square coefficient](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243793589)
- [Research log 29 — new complete orders at (b,p,k)=(2,7,2),(2,3,4),(3,2,4), with all Smith layers](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243920572)
- [Research log 30 — a short universal baseline from the prime-exponent formula, with all residuals isolated](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244104597)
- [Research log 31 — a uniform high-support formula for h, elementary norm coinvariants, and the orthogonality-rank conjecture](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244208044)
- [Research log 32 — two new complete group orders, tame-torus acceleration, and all first-digit jets for the cyclotomic comparison](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244415132)
- [Research log 33 — rank-two formula proved by a short integral power-transfer argument; exact but enormous rank-free arithmetic expression for all parameters](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244580842)
- [Research log 34 — eliminate both homological corrections via a single cyclic-subgroup transfer module](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244708934)
- [Research log 35 — exact leading discrepancy of F0 at every odd prime square; a symmetric-module model at high support; first transfer Smith layer at all depths](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244864470)
- [Research log 36 — exact exponential-polynomial form at ALL depths, only p-power bases, and an explicit finite rank cutoff](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244959547)
- [Research log 37 — exact degree of every exponential-polynomial block; sharp dyadic top-support bound; complete scalar and first-homology polynomials at exponent eight](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245140249)
- [Research log 38 — exact highest coefficients for ALL prime powers; universal leading corrections to F0 at every depth](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245313688)
- [Research log 39 — natural symmetric-square quotient, tighter second dyadic top coefficient, and a rank-free binomial formula for the low multilinear band at all primes](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245400600)
- [Research log 40 — extend the exact multilinear band, isolate the first Frobenius obstruction, and improve the scalar bounds at every depth](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245484095)
- [Research log 41 — arbitrary-subgroup norm theorem and exact multilevel Fourier-transfer bound (audited consolidation)](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245861827)
- [Research log 42 — exact first primitive Fourier residue rank at exponent four, top lift-degree rank at every prime square, and a two-sided transfer estimate](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245938976)
- [Research log 43 — universal projective-incidence Gram identity and exact all-depth incidence lattice index](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246011285)
- [Research log 44 — integral affine localization of the full translated Fourier lattice; exact local Smith form and a bounded gluing obstruction](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246106365)
- [Research log 45 — exact relative-trace descent for gluing, sharp gluing exponent at ALL cuts, and a joint lower-conductor Fourier presentation](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246224269)
- [Research log 46 — simultaneous trace theorem via integral coset extraction; exact one-field recursion and a transitive gluing filtration](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246313907)
- [Research log 47 — exact top-torsion action algebra, universal local lift decomposition, and the first-cut gluing filtration](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246428447)
- [Research log 48 — subgroup-flag syzygy complex, exact saturation theorem, local Betti resolution, and a sharp dyadic obstruction to naive gluing](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7251798664)
- [Research log 49 — return to the rank-two mechanism: marked subgroup power theorem, full periodic-cycle transfer, and the exact primitive cycle discriminant](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7251953653)
- [Research log 50 — exact last-digit GRAPH relation block, reduction to prime exponent and symmetric powers; sharp graph gluing exponent](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252028903)
- [Research log 51 — simultaneous GRAPH trace and contraction theorem, exact scalar-copy reduction, and explicit leading-jet contribution](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252143438)
- [Research log 52 — exact first-carry GRAPH evaluation rank through cutoff 4p, and a complete local trace correction INCLUDING power chains](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252373951)
- [Research log 53 — relative gluing cancellation theorem, full local relative Smith form, and exact integral/nonintegral separation](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252481878)
- [Research log 54 — re-audit of the ORIGINAL rank-two algorithm: exact invariant quotient and a relative Koszul-image theorem](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252690642)
- [Research log 55 — genuinely shorter rank-two proof by simultaneous primitive saturation and two-step cycle descent](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252751304)
- [Research log 56 — test the short rank-two proof in higher rank: plane-quotient detectors and a strict counterexample to the natural k-b transfer equality](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252893929)
- [Research log 57 — an eight-coset rank-three identity gives new UNIFORM dyadic periodic-transfer bounds](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7253249409)
- [Research log 58 — a systematic symbolic realization of the ORIGINAL incidence algorithm: exact integral tame-weight blocks, degree pruning, and boundary block evaluation](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7254108027)
- [Research log 59 — analytic elimination of ALL one- and two-coordinate tame blocks; an additional all-rank scalar weight band](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7254239548)
- [Research log 60 — uniform digit-by-digit relation-lattice update, with shared scalar/graph elimination](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7254427261)
- [Research log 61 — compact streaming Bass–Serre algorithm, universal primitive square elimination and reproducible benchmarks](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7255410101)
- [Research log 62 — eliminate enumeration of cyclic directions entirely by Nielsen closure](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7257814699)
- [Research log 63 — existence of a fixed-length arithmetic term for all three parameters (Kalmár–Mazzanti reduction)](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7258884374)
- [Research log 64 — graph potentials, one anchor per displacement, and a fully specified fixed-length packed arithmetic formula](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259033468)
- [Research log 65 — direct packed digit extraction and Hadamard multiplication; remove all predicate compilation from log64](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259130902)
- [Research log 66 — strengthen the final objective to a rank-two-style structural formula; an obstruction to fixed exponential-polynomial ansatzes](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259450072)
- [Research log 67 — simultaneous integral diagonalization of rectangular norms and a controlled-size fixed-length formula](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259501935)
- [Research log 68 — exact mixed plane–tensor quotient and fixed-length graph bound](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259562460)
- [Research log 69 — exact support-tree quotient and closed rank summation; identify the genuine interplane obstruction](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259700975)
- [Research log 70 — all-rank exponent-eight formula; exact relative norm model and folding of power classes](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259871972)
- [Research log 71 — complete exponent-nine formula; odd-prime relative model; a universal power-fold dichotomy](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260275100)
- [Research log 72 — exact all-parameter elimination of the residue-visible power relations](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260494250)
- [Research log 73 — direct cyclotomic derivative of power classes; resolve the all-depth unsafe-fold dichotomy](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260622210)
- [Research log 74 — exact all-rank gradient rank, and geometric cancellation of the joint residue/character power quotient](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260737248)
- [Research log 75 — endpoint audit: exclude a broader rank-two-style rational ansatz](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260791926)
- [Research log 76 — unweighted uniform-order presentation of the ENTIRE graph relation lattice; pairwise saturation and exact plane quotient](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7260905051)
- [Research log 77 — direct normal forms through weight p^2-1; exact three-parameter nilpotent quotient order and depth stabilization](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7261019892)
- [Research log 78 — cross the first p-adic carry at weight p^2: exact general-rank order and central Smith factors](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7261155255)
- [Research log 79 — diagonal Smith-layer transfer at arbitrary prime-power depth](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7261635503)

</details>

<details>
<summary>Issue #84 — 40 comments</summary>

- [Research log 1 — upstream update, exact target, and unconditional constant from one band](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263292998)
- [Research log 2 — strengthened frontier budget: j-1 instead of j](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263293415)
- [Research log 3 — Maran j=3: independent finite checks and simpler large cutoff](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263293816)
- [Research log 4 — reproducible independent small-prime verifier](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263363506)
- [Research log 5 — congruence-preserving interpolation and affine rigidity](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263363927)
- [Research log 6 — first global argument, weighted slope accounting (superseded by the diagonal-window argument below)](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263364274)
- [Research log 7 — NEW diagonal frontier and disjoint-window theorem: almost linear lower bound](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318)
- [Research log 8 — polylogarithmic lower bounds, Linnik and smoothed Dirichlet GRH](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391722)
- [Research log 9 — unconditional upper bound O(p/log p) by adaptive grouping of prime factors](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649)
- [Research log 10 — effective Maynard improvement and compatibility of neighboring polynomial runs](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264003620)
- [Research log 10 — logarithmic-scale rigidity bottleneck and a local obstruction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264013502)
- [Research log 11 — matching unconditional lower bound by surplus-controlled polynomial continuation](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925)
- [Research log 12 — leading-constant problem: improved global liminf and a strict one-restoration obstruction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264233711)
- [Research log 13 — directed interval summation and a rational weighted covering certificate](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264341815)
- [Research log 14 — consolidation of three parallel research branches; mixed-step differences improve the unrestricted constant](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264373085)
- [Research log 15 — structural concentration from modular-hyperbola equidistribution](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264493171)
- [Research log 16 — first explicit upper coefficient via largest-prime anchored covers](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264673478)
- [Research log 17 — factor-count-adaptive splitting: explicit upper coefficient below 8.673](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264773782)
- [Research log 18 — residue-multiplicity-sensitive matching and adaptive product bands](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264911778)
- [Research log 19 — dihedral-quandle automorphisms, spectral matching, and a limiting LP for macroscopic prime factors](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265162703)
- [Research log 20 — multiscale truncation, composite automorphism spectra, and the shared-factor obstruction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265340169)
- [Research log 21 — sliding quotient spectra and graph-limit rigidity for arbitrary transversals](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265536384)
- [Research log 22 — exact quotient-repair costs and a counterexample to spectral sufficiency](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265651451)
- [Research log 22 — multiscale dual certificate: semiprime supports give a one-restoration lower coefficient above 1.11485](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265667984)
- [Research log 23 — overlapping three-prime supports extend the multiscale dual](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265731162)
- [Research log 24 — multistart random-walk concentration (256 trajectories per prime)](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265983610)
- [Research log 24 — vanishing restoration cost under low fragmentation and a local continuum constraint](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266031515)
- [Computational follow-up to log 24 — zero sample variance at small primes and an optimizer audit](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266081414)
- [Research log 25 — genuine dihedral-quandle stability and the cross-prime transport obstruction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266141659)
- [Computational follow-up — dense prime grid and global-optimum hitting-time controls](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266237471)
- [Research log 26 — displacement-orbit repair in arbitrary columns and endpoint-free one-restoration recovery](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266280991)
- [Research log 27 — semiprime displacement orbits eliminate fragmentation from near-column rigidity](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266403675)
- [Computational follow-up — unrestricted descending-offset random walks](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266449625)
- [Research log 28 — rough-cofactor displacement orbits enlarge the rigidity basin to p/sqrt(log p)](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266509651)
- [Research log 29 — multipoint chain repair forces a discrete column dichotomy](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7270881701)
- [External applications audit update (30 November 2026)](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7270933696)
- [Research log 30 — a density-one limit without GRH for the macroscopic LP, a character-bias obstruction, and the rigid/dispersed lower-gap reduction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271058009)
- [Research note — reassessing the leading-constant strategy: a one-exception obstruction to averaged stability](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271126720)
- [Research log 31 — exact global fractional packing and a quadratic-scale obstruction to sparse infeasibility certificates](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271331508)
- [External application update — 30 November 2026](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7272192264)

</details>

<details>
<summary>Issue #93 — 7 comments</summary>

- [Research log 1 — audit of Ramm's Green-function argument and spectral reduction](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271730928)
- [Research log 2 — quandle of analytic Cauchy reflections and filtered group](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271731473)
- [Research log 3 — contact obstruction, finite ambiguity, and group orbits](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271731934)
- [Research log 4 — complex phase and topology](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271732433)
- [Research log 5 — symmetry inheritance and a quantitative orbit obstruction](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271760341)
- [Research log 6 — tangency rigidity via jets; convex hull and nonanalyticity](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271962150)
- [Research log 7 — half-space continuation threshold, its failure for a ball, and a restricted convex-hull criterion](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271986717)

</details>

<details>
<summary>Issue #98 — 4 comments</summary>

- [Research log 2 — remove nilpotency completely; orbit-count polytope identity](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272826031)
- [Research log 3 — arbitrary symmetric generating sets on every group of order p^3](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272955346)
- [External discussion with Ming-Chih Kao (30 Nov 2026)](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272996262)
- [Research log 4 — direct orbit-deletion averaging, independent of Kao's polymatroid theorem](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7273047828)

</details>

## Maintenance

When a proof is added or corrected, add/update a stable result ID and link directly to the final proof comment or commit-pinned manuscript. Mark superseded statements, preserve hypotheses and attribution, and distinguish a checked theorem from a conjecture or computational observation. Do not infer correctness from an issue's closed state.
