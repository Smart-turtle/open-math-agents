import OMAStatements.S_mo_343485

open OMA.S_mo_343485

private theorem peq {p q : P} (hu : p.u = q.u) (hv : p.v = q.v)
    (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp_all

private theorem pm {a : ℝ} (h : a^2 = 1) : a = 1 ∨ a = -1 := by
  have H : (a - 1)*(a+1) = 0 := by linarith
  rcases mul_eq_zero.mp H with e|e
  · left; linarith
  · right; linarith

private theorem symmI {a b : ℝ} (ha : a^2 = 1) (hb : -1 < b ∧ b < 1) :
    -1 < a*b ∧ a*b < 1 := by
  rcases pm ha with e|e <;> rw [e] <;> constructor <;> linarith [hb.1,hb.2]

private theorem scale {d c : ℝ} (hc : -1 < c ∧ c < 1)
    (fwd : ∀ t : ℝ, -1 < t → t < 1 → -1 < d*(t-c) ∧ d*(t-c) < 1)
    (back : ∀ t : ℝ, -1 < t → t < 1 → ∃ y, (-1 < y ∧ y < 1) ∧ d*(y-c) = t) :
    c = 0 ∧ d^2 = 1 := by
  obtain ⟨z,_,hz⟩ := back (1/2) (by norm_num) (by norm_num)
  have hd : d ≠ 0 := by intro h; rw [h] at hz; linarith
  have refl (t : ℝ) (l : -1 < t) (r : t < 1) : -1 < 2*c-t ∧ 2*c-t < 1 := by
    obtain ⟨hl,hr⟩ := fwd t l r
    obtain ⟨y,hy,h⟩ := back (-(d*(t-c))) (by linarith) (by linarith)
    have e : y = 2*c-t := mul_left_cancel₀ hd (by linarith)
    rwa [← e]
  have C : c = 0 := by
    rcases lt_trichotomy c 0 with h|h|h
    · linarith [(refl (c+1) (by linarith [hc.1]) (by linarith)).1]
    · exact h
    · linarith [(refl (c-1) (by linarith) (by linarith [hc.2])).2]
  subst c
  simp only [sub_zero] at fwd back
  have aux : ¬ (-1 < d ∧ d < 1) := by
    intro h
    obtain ⟨y,hy,e⟩ := back d h.1 h.2
    have : y = 1 := mul_left_cancel₀ hd (by simpa using e)
    linarith [hy.2]
  have aux' : ¬ (-1 < d⁻¹ ∧ d⁻¹ < 1) := by
    intro h
    have t := (fwd d⁻¹ h.1 h.2).2
    rw [mul_inv_cancel₀ hd] at t
    exact lt_irrefl _ t
  refine ⟨rfl, ?_⟩
  have e : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  push Not at aux aux'
  by_cases h : -1 < d
  · have he := aux h
    have hi : 0 < d⁻¹ := inv_pos.mpr (by linarith)
    have hj := aux' (by linarith)
    have : d = 1 := by nlinarith
    rw [this]; norm_num
  · have he : d ≤ -1 := by linarith
    have hi : d⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have hj : d⁻¹ ≤ -1 := by by_contra! a; linarith [aux' a]
    have : d = -1 := by nlinarith
    rw [this]; norm_num

private noncomputable def O : P := ⟨0,0,0,0⟩
private noncomputable def L : P := ⟨0,1,0,0⟩
private noncomputable def X : P := ⟨0,0,1,0⟩
private noncomputable def Y : P := ⟨0,0,0,1⟩
private noncomputable def H : P := ⟨1/2,0,0,0⟩

/-- The difference of the two squared separations from O and L has
bounded range. Surjectivity lets us test that difference after applying
f at arbitrary v. This pins down the null coordinate without assuming
in advance that f is affine. -/
private theorem nullAxis {f : P → P} (hf : Iso f) :
    ∃ e : ℝ, e^2 = 1 ∧ ∀ p, inside p → (f p).u = e*p.u := by
  have zo : inside O := by norm_num [inside,O]
  have zl : inside L := by norm_num [inside,L]
  have bound (v : ℝ) :
      -2 < gap (f L) ⟨0,v,0,0⟩ - gap (f O) ⟨0,v,0,0⟩ ∧
      gap (f L) ⟨0,v,0,0⟩ - gap (f O) ⟨0,v,0,0⟩ < 2 := by
    obtain ⟨p,hp,h⟩ := hf.2.1 ⟨0,v,0,0⟩ (by norm_num [inside])
    rw [← h, hf.2.2.2 _ _ zl hp, hf.2.2.2 _ _ zo hp]
    simp [gap,L,O]
    constructor <;> linarith [hp.1,hp.2]
  have hu : (f L).u = (f O).u := by
    by_contra h
    have h' := sub_ne_zero.mpr h
    have e := (bound (2/((f L).u-(f O).u))).1
    have b := (bound 0).2
    unfold gap at e b
    have k : ((f L).u-(f O).u)*(2/((f L).u-(f O).u)) = 2 := by field_simp
    linarith
  have eq := hf.2.2.2 _ _ zl zo
  rw [gap,hu] at eq
  rw [show gap L O = 0 by norm_num [gap,L,O]] at eq
  have hx : (f L).x = (f O).x := by
    nlinarith [sq_nonneg ((f L).y-(f O).y)]
  have hy : (f L).y = (f O).y := by
    nlinarith [sq_nonneg ((f L).x-(f O).x)]
  let d := (f L).v-(f O).v
  have line (p : P) (hp : inside p) : d*((f p).u-(f O).u) = p.u := by
    have a := hf.2.2.2 _ _ zl hp
    have b := hf.2.2.2 _ _ zo hp
    unfold gap at a b
    rw [hu,hx,hy] at a
    dsimp [d,L,O] at *
    linarith only [a,b]
  obtain ⟨hc,hd⟩ := scale (d := d) (hf.1 O zo) (by
    intro t ht ht'
    obtain ⟨p,hp,e⟩ := hf.2.1 ⟨t,0,0,0⟩ ⟨ht,ht'⟩
    simpa [e] using (show -1 < d*((f p).u-(f O).u) ∧ d*((f p).u-(f O).u) < 1 by
      rw [line p hp]; exact hp)) (by
    intro t ht ht'
    exact ⟨_, hf.1 ⟨t,0,0,0⟩ ⟨ht,ht'⟩, line _ ⟨ht,ht'⟩⟩)
  refine ⟨d,hd,fun p hp => ?_⟩
  rw [← line p hp,hc]
  linear_combination -(f p).u * hd

private theorem preserves {h : Param} (hh : valid h) (p q : P) :
    gap (act h p) (act h q) = gap p q := by
  obtain ⟨he,hs,hr⟩ := hh
  let x := p.x-q.x+h.i*(p.u-q.u)
  let y := p.y-q.y+h.j*(p.u-q.u)
  have rot : (h.a*x-h.s*h.b*y)^2 + (h.b*x+h.s*h.a*y)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*hr + (h.a^2+h.b^2)*y^2*hs
  have dx : (act h p).x-(act h q).x = h.a*x-h.s*h.b*y := by dsimp [act,x,y]; ring
  have dy : (act h p).y-(act h q).y = h.b*x+h.s*h.a*y := by dsimp [act,x,y]; ring
  rw [gap,dx,dy,sub_sub,rot]
  dsimp [x,y,act,gap]
  linear_combination (2*(p.u-q.u)*(p.v-q.v+h.i*(p.x-q.x)+h.j*(p.y-q.y)+
    (h.i^2+h.j^2)*(p.u-q.u)/2))*he

private theorem onto {h : Param} (hh : valid h) (q : P) (hq : inside q) :
    ∃ p, inside p ∧ act h p = q := by
  obtain ⟨he,hs,hr⟩ := hh
  let x := h.a*(q.x-h.k)+h.b*(q.y-h.l)
  let y := h.s*(-h.b*(q.x-h.k)+h.a*(q.y-h.l))
  let u := h.e*q.u
  let z := x-h.i*u
  let w := y-h.j*u
  refine ⟨⟨u,h.e*(q.v-h.m)-h.i*z-h.j*w-(h.i^2+h.j^2)*u/2,z,w⟩,
    symmI he hq, peq ?_ ?_ ?_ ?_⟩
  · dsimp [act,u]; linear_combination q.u*he
  · dsimp [act]; linear_combination (q.v-h.m)*he
  · dsimp [act,z,w,x,y]
    linear_combination (q.x-h.k)*hr +
      h.b*(h.b*(q.x-h.k)-h.a*(q.y-h.l))*hs
  · dsimp [act,z,w,x,y]
    linear_combination (q.y-h.l)*hr +
      h.a*(-h.b*(q.x-h.k)+h.a*(q.y-h.l))*hs

private theorem separates (p q : P)
    (h : ∀ t, inside t → gap p t = gap q t) : p = q := by
  have o := h O (by norm_num [inside,O])
  have l := h L (by norm_num [inside,L])
  have x := h X (by norm_num [inside,X])
  have y := h Y (by norm_num [inside,Y])
  have b := h H (by norm_num [inside,H])
  dsimp [O,L,X,Y,H,gap] at o l x y b
  apply peq <;> linarith

private theorem realize (h : Param) (hh : valid h) :
    Iso (act h) ∧ readParam (act h) = h := by
  constructor
  · refine ⟨fun p hp => symmI hh.1 hp, onto hh, ?_, fun p q _ _ => preserves hh p q⟩
    intro p q _ _ e
    apply separates
    intro t _
    rw [← preserves hh p t, ← preserves hh q t,e]
  · obtain ⟨he,_,hr⟩ := hh
    have rot : h.a*(h.s*h.a)+h.b*(h.s*h.b) = h.s := by linear_combination h.s*hr
    have i : h.e*(h.e*h.i) = h.i := by linear_combination h.i*he
    have j : h.e*(h.e*h.j) = h.j := by linear_combination h.j*he
    have e : 2*(h.e*2⁻¹) = h.e := by ring
    simp [readParam,act,e,rot,i,j]

private theorem orth {a b c d : ℝ} (u : a^2+b^2 = 1) (v : c^2+d^2 = 1)
    (w : a*c+b*d = 0) :
    (a*d-b*c)^2 = 1 ∧ c = -(a*d-b*c)*b ∧ d = (a*d-b*c)*a := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (c^2+d^2)*u + v - (a*c+b*d)*w
  · linear_combination a*w - c*u
  · linear_combination b*w - d*u

private theorem solveXY {a b c d x y t z : ℝ}
    (u : a^2+b^2 = 1) (v : c^2+d^2 = 1) (w : a*c+b*d = 0)
    (h : a*x+b*y = t) (k : c*x+d*y = z) :
    x = a*t+c*z ∧ y = b*t+d*z := by
  obtain ⟨hs,hc,hd⟩ := orth u v w
  let s := a*d-b*c
  have h1 : c = -s*b := hc
  have h2 : d = s*a := hd
  have h3 : s^2 = 1 := hs
  rw [h1,h2] at k ⊢
  constructor
  · linear_combination a*h - s*b*k - x*u - b*(b*x-a*y)*h3
  · linear_combination b*h + s*a*k - y*u - a*(a*y-b*x)*h3

/-- Recover the last coordinate by comparison with O. On its own
null leaf this comparison loses the v term, so first compare H with O
and then use H as the reference event. -/
private theorem recoverV {f : P → P} (hf : Iso f) {h : Param} (hh : valid h)
    (base : (f O).v = (act h O).v)
    (same : ∀ p, inside p → (f p).u = (act h p).u ∧
      (f p).x = (act h p).x ∧ (f p).y = (act h p).y) :
    ∀ p, inside p → f p = act h p := by
  have pair (p q : P) (hp : inside p) (hq : inside q) (ne : p.u ≠ q.u)
      (eq : (f q).v = (act h q).v) : (f p).v = (act h p).v := by
    obtain ⟨pu,px,py⟩ := same p hp
    obtain ⟨qu,qx,qy⟩ := same q hq
    have step := (hf.2.2.2 _ _ hp hq).trans (preserves hh p q).symm
    unfold gap at step
    rw [pu,px,py,qu,qx,qy,eq] at step
    have hd : (act h p).u - (act h q).u ≠ 0 := by
      dsimp [act]
      rcases pm hh.1 with he|he <;> rw [he] <;> intro eqn <;> apply ne <;> linarith only [eqn]
    apply mul_left_cancel₀ hd
    linarith only [step]
  intro p hp
  obtain ⟨a,b,c⟩ := same p hp
  refine peq a ?_ b c
  have ho : inside O := by norm_num [inside,O]
  by_cases he : p.u = O.u
  · have t : inside H := by norm_num [inside,H]
    have d : H.u ≠ O.u := by norm_num [H,O]
    exact pair p H hp t (he ▸ d.symm) (pair H O t ho d base)
  · exact pair p O hp ho he base

private noncomputable def dx (f : P → P) (p : P) : ℝ := (f p).x-(f O).x
private noncomputable def dy (f : P → P) (p : P) : ℝ := (f p).y-(f O).y
private noncomputable def boost (f : P → P) (e : ℝ) (p : P) : ℝ := e*((f p).v-(f O).v)

private theorem polar {f : P → P} (hf : Iso f) {e : ℝ}
    (hu : ∀ p, inside p → (f p).u = e*p.u)
    (q : P) (hq : inside q) (uq : q.u = 0) (vq : q.v = 0)
    (p : P) (hp : inside p) :
    dx f q*dx f p + dy f q*dy f p = q.x*p.x+q.y*p.y+boost f e q*p.u := by
  have ho : inside O := by norm_num [inside,O]
  have a := hf.2.2.2 q p hq hp
  have b := hf.2.2.2 q O hq ho
  have c := hf.2.2.2 p O hp ho
  unfold gap at a b c
  rw [hu p hp,hu q hq,uq,vq] at a
  rw [hu q hq,hu O ho,uq,vq] at b
  rw [hu p hp,hu O ho] at c
  dsimp [dx,dy,boost,O] at *
  linear_combination (a-b-c)/2

private theorem classify {f : P → P} (hf : Iso f) :
    ∃ h, valid h ∧ ∀ p, inside p → f p = act h p := by
  obtain ⟨e,he,hu⟩ := nullAxis hf
  have ix : inside X := by norm_num [inside,X]
  have iy : inside Y := by norm_num [inside,Y]
  have left (p : P) (hp : inside p) :
      dx f X*dx f p+dy f X*dy f p = p.x+boost f e X*p.u := by
    simpa only [show X.x = 1 from rfl, show X.y = 0 from rfl, one_mul, zero_mul,add_zero]
      using polar hf hu X ix rfl rfl p hp
  have right (p : P) (hp : inside p) :
      dx f Y*dx f p+dy f Y*dy f p = p.y+boost f e Y*p.u := by
    simpa only [show Y.x = 0 from rfl, show Y.y = 1 from rfl, one_mul,zero_mul,zero_add]
      using polar hf hu Y iy rfl rfl p hp
  have a : dx f X ^ 2 + dy f X ^ 2 = 1 := by
    simpa only [sq,show X.x = 1 from rfl,show X.u = 0 from rfl,mul_zero,add_zero] using left X ix
  have b : dx f Y ^ 2 + dy f Y ^ 2 = 1 := by
    simpa only [sq,show Y.y = 1 from rfl,show Y.u = 0 from rfl,mul_zero,add_zero] using right Y iy
  have c : dx f X*dx f Y+dy f X*dy f Y = 0 := by
    simpa only [show Y.x = 0 from rfl,show Y.u = 0 from rfl,mul_zero,add_zero] using left Y iy
  obtain ⟨hs,hx,hy⟩ := orth a b c
  let h : Param := ⟨e,dx f X*dy f Y-dy f X*dx f Y,dx f X,dy f X,
    boost f e X,boost f e Y,(f O).x,(f O).y,(f O).v⟩
  have hh : valid h := ⟨he,hs,a⟩
  refine ⟨h,hh,recoverV hf hh ?_ ?_⟩
  · simp [h,act,O]
  · intro p hp
    refine ⟨hu p hp,?_⟩
    obtain ⟨u,v⟩ := solveXY a b c (left p hp) (right p hp)
    rw [hx] at u
    rw [hy] at v
    change (f p).x-(f O).x = _ at u
    change (f p).y-(f O).y = _ at v
    dsimp [h,act]
    constructor <;> linarith only [u,v]

private theorem normalForm (f : P → P) :
    Iso f ↔ valid (readParam f) ∧ ∀ p, inside p → f p = act (readParam f) p := by
  constructor
  · intro hf
    obtain ⟨h,hh,eq⟩ := classify hf
    have a : readParam f = readParam (act h) := by
      change (⟨2*(f H).u,dx f X*dy f Y-dy f X*dx f Y,dx f X,dy f X,
        boost f (2*(f H).u) X,boost f (2*(f H).u) Y,(f O).x,(f O).y,(f O).v⟩ : Param) = _
      unfold dx dy boost
      rw [eq H (by norm_num [inside,H]),eq O (by norm_num [inside,O]),
          eq X (by norm_num [inside,X]),eq Y (by norm_num [inside,Y])]
      rfl
    rw [a,(realize h hh).2]
    exact ⟨hh,eq⟩
  · rintro ⟨hh,eq⟩
    obtain ⟨a,b,c,d⟩ := (realize _ hh).1
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      rw [eq p hp]
      exact a p hp
    · intro q hq
      obtain ⟨p,hp,r⟩ := b q hq
      exact ⟨p,hp,(eq p hp).trans r⟩
    · intro p q hp hq t
      rw [eq p hp,eq q hq] at t
      exact c _ _ hp hq t
    · intro p q hp hq
      rw [eq p hp,eq q hq]
      exact d _ _ hp hq

/-- Each choice of the two group signs has two overlapping rational
charts. The chart sign selects a missing pole, leaving exactly the six
free coordinates t, i, j, k, l and m. -/
private theorem atlas : SixCharts := by
  refine ⟨?_,?_,?_⟩
  · intro e s r t i j k l m he hs hr
    have h : 0 < 1+t^2 := by positivity
    have u : 1+r*(r*((1-t^2)/(1+t^2))) = 2/(1+t^2) := by
      rw [← mul_assoc,← sq,hr,one_mul]
      field_simp
      ring
    dsimp [chart,valid]
    refine ⟨⟨he,hs,?_⟩,?_,?_⟩
    · rw [mul_pow,hr]
      field_simp
      ring
    · rw [u]
      positivity
    · rw [u]
      field_simp
  · intro h _
    by_cases hz : 1+h.a = 0
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by simpa using hz⟩
  · rintro ⟨e,s,a,b,i,j,k,l,m⟩ ⟨_,_,hab⟩ r hr hn
    dsimp at hab hn ⊢
    let t := b/(1+r*a)
    have z : 0 < 1+t^2 := by positivity
    have d : (1+r*a)*(1+t^2) = 2 := by
      dsimp [t]
      field_simp
      linear_combination hab + a^2*hr
    have y : (1+r*a)*t = b := by dsimp [t]; field_simp
    have ha : r*((1-t^2)/(1+t^2)) = a := by
      rw [← mul_div_assoc,div_eq_iff z.ne']
      linear_combination -r*d + a*(1+t^2)*hr
    have hb : 2*t/(1+t^2) = b := by
      rw [div_eq_iff z.ne']
      linear_combination -t*d + (1+t^2)*y
    unfold chart
    rw [ha,hb]

private theorem leaves (p q : P) (hp : inside p) (hq : inside q) :
    (∃ f : P → P, Iso f ∧ f p = q) ↔ q.u = p.u ∨ q.u = -p.u := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨e,he,hu⟩ := nullAxis hf
    rw [hu p hp]
    rcases pm he with t|t <;> simp [t]
  · intro h
    obtain ⟨e,he,eq⟩ : ∃ e : ℝ, e^2 = 1 ∧ e*p.u = q.u := by
      rcases h with t|t
      · exact ⟨1,by norm_num,by linarith⟩
      · exact ⟨-1,by norm_num,by linarith⟩
    let a : Param := ⟨e,1,1,0,0,0,q.x-p.x,q.y-p.y,q.v-e*p.v⟩
    refine ⟨act a,(realize a (by norm_num [valid,a,he])).1,peq eq ?_ ?_ ?_⟩ <;>
      dsimp [act,a] <;> ring

private theorem radical (w : P) :
    (w.u = 0 ∧ ∀ z : P, z.u = 0 → g w z = 0) ↔
      w.u = 0 ∧ w.x = 0 ∧ w.y = 0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,by simpa [g,X] using k X rfl,by simpa [g,Y] using k Y rfl⟩
  · rintro ⟨u,x,y⟩
    exact ⟨u,fun z hz => by simp [g,u,x,y,hz]⟩

theorem OMA.solution : type_of% @OMA.S_mo_343485.main := by
  exact ⟨normalForm, realize, atlas, leaves, radical⟩
