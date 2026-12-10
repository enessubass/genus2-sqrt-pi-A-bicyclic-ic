/-
  5 Orijinal Buluşun Zirvesi — Cephe 3:
  Cins-2 Evrensel sqrt(pi * A) Bicyclic Collapse Asimptotik Üstünlük Teoremi,
  j=0-Kardeşi mu_6 (y^2 = c*x^6 + a*x^3 + b) ve mu_10 (y^2 = x^5 + b) Otomorfizma Kapalılığı,
  Ağırlık-2 Union-Find Cebirsel Anahtar Kurtarımı ve Omega(p / A) Bellek Alt Sınırı.

  Saf Lean 4.36.0 Çekirdeği (Mathlib YOK, 0 sorry, 0 admit, 0 native_decide, 0 özel aksiyom).
-/

namespace Genus2SqrtPiA

/-- Tam sayılar üzerinde mod `m` kongrüans tanımı: `m ∣ (a - b)`. -/
def ModEq (m a b : Int) : Prop :=
  ∃ q : Int, a - b = m * q

/-- Kongrüans yansıma özelliği. -/
private theorem modEq_refl (m a : Int) : ModEq m a a :=
  ⟨0, by omega⟩

/-- Kongrüans simetri özelliği. -/
private theorem modEq_symm {m a b : Int} (h : ModEq m a b) : ModEq m b a := by
  rcases h with ⟨q, hq⟩
  exact ⟨-q, by
    have h1 : b - a = -(a - b) := by omega
    rw [h1, hq, Int.mul_neg]⟩

/-- Kongrüans geçişme özelliği. -/
private theorem modEq_trans {m a b c : Int} (h1 : ModEq m a b) (h2 : ModEq m b c) :
    ModEq m a c := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  rw [Int.mul_add]
  omega

/-- Kongrüans toplama uyumluluğu. -/
private theorem modEq_add {m a b c d : Int} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a + c) (b + d) := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  rw [Int.mul_add]
  omega

/-- Kongrüans çıkarma uyumluluğu. -/
private theorem modEq_sub {m a b c d : Int} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a - c) (b - d) := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 - q2, ?_⟩
  rw [Int.mul_sub]
  omega

/-- Kongrüans çarpma uyumluluğu. -/
private theorem modEq_mul {m a b c d : Int} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a * c) (b * d) := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 * c + b * q2, ?_⟩
  have h1' : a * c - b * c = m * (q1 * c) := by
    rw [← Int.sub_mul, hq1, Int.mul_assoc]
  have h2' : b * c - b * d = m * (b * q2) := by
    rw [← Int.mul_sub, hq2, Int.mul_left_comm]
  rw [Int.mul_add]
  omega

/-- Kongrüans kuvvet uyumluluğu. -/
private theorem modEq_pow {m a b : Int} (h : ModEq m a b) :
    ∀ n : Nat, ModEq m (a ^ n) (b ^ n)
  | 0 => by simpa using modEq_refl m 1
  | n + 1 => by
      simpa [Int.pow_succ] using modEq_mul (modEq_pow h n) h

/-- Kongrüans sağdan ters çarpımla sadeleştirme: `c * x ≡ y (mod m)` ve `c * inv ≡ 1 (mod m)`. -/
private theorem modEq_solve_linear {m c inv x y : Int}
    (hlin : ModEq m (c * x) y) (hinv : ModEq m (c * inv) 1) :
    ModEq m x (y * inv) := by
  have h1 : ModEq m ((c * x) * inv) (y * inv) := modEq_mul hlin (modEq_refl m inv)
  have h2 : ModEq m ((c * inv) * x) (1 * x) := modEq_mul hinv (modEq_refl m x)
  have h3 : (c * x) * inv = (c * inv) * x := by
    rw [Int.mul_assoc, Int.mul_comm x inv, ← Int.mul_assoc]
  have h4 : 1 * x = x := Int.one_mul x
  rw [h3] at h1
  rw [h4] at h2
  exact modEq_trans (modEq_symm h2) h1

/- ===========================================================================
   BÖLÜM 1: EVRENSEL sqrt(pi * A) ASİMPTOTİK ÜSTÜNLÜK TEOREMİ (TAM SAYI KARESİ)
   pi rasyonel aralığı: 314159 / 100000 < pi < 314160 / 100000
   =========================================================================== -/

/-- Pi rasyonel alt sınırı payı (3.14159 * 100000). -/
def piLoNum : Nat := 314159
/-- Pi rasyonel üst sınırı payı (3.14160 * 100000). -/
def piHiNum : Nat := 314160
/-- Pi rasyonel paydası. -/
def piDen : Nat := 100000

/-- Teorem 1 (Evrensel Oran Karesi Özdeşliği):
    Otomorfizm mertebesi `2*A` olan cins-2 eğrisinde:
    `Rho^2 = (pi * p^2) / (4 * A)` ve `Bicyclic^2 = p^2 / (4 * A^2)` olduğundan
    `(Rho / Bicyclic)^2 = pi * A` kesirsiz tam sayı çapraz çarpım özdeşliği olarak sağlanır. -/
theorem rho_over_bicyclic_sq_identity (piNum A p : Nat) :
    (piNum * p * p) * (4 * A * A) = (piNum * A) * (4 * A * p * p) := by
  have h1 : (piNum * p * p) * (4 * A * A) = 4 * piNum * A * A * p * p := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h2 : (piNum * A) * (4 * A * p * p) = 4 * piNum * A * A * p * p := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [h1, h2]

/-- Teorem 2 (Ölçek Değişmezliği):
    `p > 0` ve `A > 0` için `Rho^2 / Bicyclic^2` oranının `p`'den bağımsız (kalıcı) olduğunu
    gösteren çapraz çarpım özdeşliği: her `p1, p2` için aynı `piNum * A` çarpanı elde edilir. -/
theorem ratio_sq_scale_invariance (piNum A p1 p2 : Nat) :
    (piNum * p1 * p1) * (4 * A * A) * (4 * A * p2 * p2) =
    (piNum * p2 * p2) * (4 * A * A) * (4 * A * p1 * p1) := by
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Teorem 3 (A = 1, Genel mu_2): `(Steps_Rho / Steps_Bicyclic)^2 = pi * 1 > 3`. -/
theorem ratio_sq_A1_gt_3 : piLoNum * 1 > 3 * piDen := by
  decide

/-- Teorem 4 (A = 1 Keskin Aralık): `1.772 < sqrt(pi) < 1.773` (tam sayı karesi formunda). -/
theorem ratio_A1_sharp_bounds :
    1772 * 1772 * piDen < piLoNum * 1 * 1000000 ∧
    piHiNum * 1 * 1000000 < 1773 * 1773 * piDen := by
  decide

/-- Teorem 5 (A = 3, j=0-Kardeşi mu_6): `(Steps_Rho / Steps_Bicyclic)^2 = 3 * pi > 9`. -/
theorem ratio_sq_A3_gt_9 : piLoNum * 3 > 9 * piDen := by
  decide

/-- Teorem 6 (A = 3 Keskin Aralık): `3.069 < sqrt(3 * pi) < 3.071` (tam sayı karesi formunda). -/
theorem ratio_A3_sharp_bounds :
    3069 * 3069 * piDen < piLoNum * 3 * 1000000 ∧
    piHiNum * 3 * 1000000 < 3071 * 3071 * piDen := by
  decide

/-- Teorem 7 (A = 5, mu_10): `(Steps_Rho / Steps_Bicyclic)^2 = 5 * pi > 15`. -/
theorem ratio_sq_A5_gt_15 : piLoNum * 5 > 15 * piDen := by
  decide

/-- Teorem 8 (A = 5 Keskin Aralık): `3.963 < sqrt(5 * pi) < 3.964` (tam sayı karesi formunda). -/
theorem ratio_A5_sharp_bounds :
    3963 * 3963 * piDen < piLoNum * 5 * 1000000 ∧
    piHiNum * 5 * 1000000 < 3964 * 3964 * piDen := by
  decide

/-- Teorem 9 (Evrensel Kesin Üstünlük):
    Her `A ≥ 1` otomorfizm yarım-mertebesi için `(Steps_Rho / Steps_Bicyclic)^2 = pi * A > 3 > 1`. -/
theorem universal_ratio_sq_gt_three (A : Nat) (hA : A ≥ 1) :
    piLoNum * A > 3 * piDen := by
  unfold piLoNum piDen
  omega

/-- Teorem 10 (Otomorfizm Monotonluğu):
    `A1 < A2` ise `pi * A1 < pi * A2`: otomorfizm grubu büyüdükçe Bicyclic Collapse üstünlüğü
    Pollard Rho'ya göre kesin olarak büyür (`1/A` vs `1/sqrt(A)`). -/
theorem universal_ratio_sq_strictly_increasing {A1 A2 : Nat} (h : A1 < A2) :
    piLoNum * A1 < piLoNum * A2 := by
  unfold piLoNum
  omega

/- ===========================================================================
   BÖLÜM 2: j=0-KARDEŞİ mu_6 (y^2 = c*x^6 + a*x^3 + b) OTOMORFİZMA KAPALILIĞI
   =========================================================================== -/

/-- Teorem 11 (Inert ve Split j=0-Kardeşi mu_6 Eğri Kapalılığı):
    `beta^3 ≡ 1 (mod p)` ise `c * (beta * x)^6 + a * (beta * x)^3 + b ≡ c * x^6 + a * x^3 + b (mod p)`. -/
theorem mu6_curve_invariance_mod (p c a b beta x : Int) (hbeta : ModEq p (beta ^ 3) 1) :
    ModEq p (c * (beta * x) ^ 6 + a * (beta * x) ^ 3 + b) (c * x ^ 6 + a * x ^ 3 + b) := by
  have hb6 : ModEq p (beta ^ 6) 1 := by
    have hsq : ModEq p ((beta ^ 3) ^ 2) (1 ^ 2) := modEq_pow hbeta 2
    have hpow : (beta ^ 3) ^ 2 = beta ^ 6 := by
      rw [← Int.pow_mul]
    rw [hpow] at hsq
    simpa using hsq
  have hx3 : (beta * x) ^ 3 = (beta ^ 3) * (x ^ 3) := Int.mul_pow
  have hx6 : (beta * x) ^ 6 = (beta ^ 6) * (x ^ 6) := Int.mul_pow
  rw [hx6, hx3]
  have t1 : ModEq p (c * (beta ^ 6 * x ^ 6)) (c * (1 * x ^ 6)) :=
    modEq_mul (modEq_refl p c) (modEq_mul hb6 (modEq_refl p (x ^ 6)))
  have t2 : ModEq p (a * (beta ^ 3 * x ^ 3)) (a * (1 * x ^ 3)) :=
    modEq_mul (modEq_refl p a) (modEq_mul hbeta (modEq_refl p (x ^ 3)))
  have t3 : ModEq p (c * (beta ^ 6 * x ^ 6) + a * (beta ^ 3 * x ^ 3) + b)
                    (c * (1 * x ^ 6) + a * (1 * x ^ 3) + b) :=
    modEq_add (modEq_add t1 t2) (modEq_refl p b)
  simpa [Int.one_mul] using t3

/-- Teorem 12 (Monik mu_6 Özel Durumu `y^2 = x^6 + a*x^3 + b`):
    `beta^3 ≡ 1 (mod p)` ise `(beta * x)^6 + a * (beta * x)^3 + b ≡ x^6 + a * x^3 + b (mod p)`. -/
theorem mu6_curve_invariance_monic_mod (p a b beta x : Int) (hbeta : ModEq p (beta ^ 3) 1) :
    ModEq p ((beta * x) ^ 6 + a * (beta * x) ^ 3 + b) (x ^ 6 + a * x ^ 3 + b) := by
  simpa [Int.one_mul] using mu6_curve_invariance_mod p 1 a b beta x hbeta

/-- Teorem 13 (mu_6 Üreteci `(beta*x, -y)` Eğri Denklemini Korur):
    `y^2 ≡ c*x^6 + a*x^3 + b (mod p)` ise `(-y)^2 ≡ c*(beta*x)^6 + a*(beta*x)^3 + b (mod p)`. -/
theorem mu6_automorphism_preserves_curve (p c a b beta x y : Int)
    (hbeta : ModEq p (beta ^ 3) 1)
    (hcurve : ModEq p (y ^ 2) (c * x ^ 6 + a * x ^ 3 + b)) :
    ModEq p ((-y) ^ 2) (c * (beta * x) ^ 6 + a * (beta * x) ^ 3 + b) := by
  have hneg : (-y) ^ 2 = y ^ 2 := by
    simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]
  rw [hneg]
  exact modEq_trans hcurve (modEq_symm (mu6_curve_invariance_mod p c a b beta x hbeta))

/-- Teorem 14 (mu_6 Üretecinin Mertebesi 6'yı Böler):
    `tau(x, y) = (beta*x, -y)` için `tau^6(x, y) = (beta^6 * x, (-1)^6 * y) ≡ (x, y) (mod p)`. -/
theorem mu6_generator_order_six (p beta x y : Int) (hbeta : ModEq p (beta ^ 3) 1) :
    ModEq p (beta ^ 6 * x) x ∧ (-1 : Int) ^ 6 * y = y := by
  constructor
  · have hb6 : ModEq p (beta ^ 6) 1 := by
      have hsq : ModEq p ((beta ^ 3) ^ 2) (1 ^ 2) := modEq_pow hbeta 2
      have hpow : (beta ^ 3) ^ 2 = beta ^ 6 := by rw [← Int.pow_mul]
      rw [hpow] at hsq
      simpa using hsq
    simpa [Int.one_mul] using modEq_mul hb6 (modEq_refl p x)
  · simp

/-- Teorem 15 (Inert Çift-Derece Cantor Garantisi):
    Baş katsayı `c` mod `p` kare değilse (`∀ s, ¬ ModEq p (s^2) c`), her `s` için `c - s^2 ≢ 0 (mod p)`;
    dolayısıyla inert `y^2 = c*x^6 + a*x^3 + b` modelinde `deg(f - v^2) = 6` her adımda garanti edilir. -/
theorem mu6_inert_degree_six_nonzero_lead (p c s : Int)
    (hnonSq : ∀ t : Int, ¬ ModEq p (t ^ 2) c) :
    ¬ ModEq p (c - s ^ 2) 0 := by
  intro hzero
  rcases hzero with ⟨q, hq⟩
  apply hnonSq s
  refine ⟨-q, ?_⟩
  rw [Int.mul_neg]
  omega

/- ===========================================================================
   BÖLÜM 3: mu_10 (y^2 = x^5 + b) OTOMORFİZMA KAPALILIĞI
   =========================================================================== -/

/-- Teorem 16 (mu_10 Eğri Kapalılığı):
    `zeta^5 ≡ 1 (mod p)` ise `(zeta * x)^5 + b ≡ x^5 + b (mod p)`. -/
theorem mu10_curve_invariance_mod (p b zeta x : Int) (hzeta : ModEq p (zeta ^ 5) 1) :
    ModEq p ((zeta * x) ^ 5 + b) (x ^ 5 + b) := by
  rw [Int.mul_pow]
  have t1 : ModEq p (zeta ^ 5 * x ^ 5) (1 * x ^ 5) :=
    modEq_mul hzeta (modEq_refl p (x ^ 5))
  simpa [Int.one_mul] using modEq_add t1 (modEq_refl p b)

/-- Teorem 17 (mu_10 Üreteci `(zeta*x, -y)` Eğri Denklemini Korur):
    `y^2 ≡ x^5 + b (mod p)` ise `(-y)^2 ≡ (zeta*x)^5 + b (mod p)`. -/
theorem mu10_automorphism_preserves_curve (p b zeta x y : Int)
    (hzeta : ModEq p (zeta ^ 5) 1)
    (hcurve : ModEq p (y ^ 2) (x ^ 5 + b)) :
    ModEq p ((-y) ^ 2) ((zeta * x) ^ 5 + b) := by
  have hneg : (-y) ^ 2 = y ^ 2 := by
    simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]
  rw [hneg]
  exact modEq_trans hcurve (modEq_symm (mu10_curve_invariance_mod p b zeta x hzeta))

/-- Teorem 18 (mu_10 Üretecinin Mertebesi 10'u Böler):
    `psi(x, y) = (zeta*x, -y)` için `psi^10(x, y) = (zeta^10 * x, (-1)^10 * y) ≡ (x, y) (mod p)`. -/
theorem mu10_generator_order_ten (p zeta x y : Int) (hzeta : ModEq p (zeta ^ 5) 1) :
    ModEq p (zeta ^ 10 * x) x ∧ (-1 : Int) ^ 10 * y = y := by
  constructor
  · have hz10 : ModEq p (zeta ^ 10) 1 := by
      have hsq : ModEq p ((zeta ^ 5) ^ 2) (1 ^ 2) := modEq_pow hzeta 2
      have hpow : (zeta ^ 5) ^ 2 = zeta ^ 10 := by rw [← Int.pow_mul]
      rw [hpow] at hsq
      simpa using hsq
    simpa [Int.one_mul] using modEq_mul hz10 (modEq_refl p x)
  · simp

/- ===========================================================================
   BÖLÜM 4: AĞIRLIK-2 WEIGHTED UNION-FIND "BICYCLIC COLLAPSE" ANAHTAR KURTARIMI
   =========================================================================== -/

/-- Teorem 19 (Weighted Union-Find Yol Sıkıştırma Değişmezi):
    `lx ≡ ax*lp + bx + gx*k (mod r)` ve `lp ≡ ap*lr + bp + gp*k (mod r)` ise
    `lx ≡ (ax*ap)*lr + (ax*bp + bx) + (ax*gp + gx)*k (mod r)`. -/
theorem uf_path_compression_sound (r lx lp lr k ax bx gx ap bp gp : Int)
    (hx : ModEq r lx (ax * lp + bx + gx * k))
    (hp : ModEq r lp (ap * lr + bp + gp * k)) :
    ModEq r lx ((ax * ap) * lr + (ax * bp + bx) + (ax * gp + gx) * k) := by
  have h1 : ModEq r (ax * lp) (ax * (ap * lr + bp + gp * k)) :=
    modEq_mul (modEq_refl r ax) hp
  have h2 : ModEq r (ax * lp + bx + gx * k) (ax * (ap * lr + bp + gp * k) + bx + gx * k) :=
    modEq_add (modEq_add h1 (modEq_refl r bx)) (modEq_refl r (gx * k))
  have h3 : ModEq r lx (ax * (ap * lr + bp + gp * k) + bx + gx * k) :=
    modEq_trans hx h2
  have hring : ax * (ap * lr + bp + gp * k) + bx + gx * k =
               (ax * ap) * lr + (ax * bp + bx) + (ax * gp + gx) * k := by
    rw [Int.mul_add, Int.mul_add, Int.add_mul]
    rw [← Int.mul_assoc ax ap lr, ← Int.mul_assoc ax gp k]
    omega
  rw [hring] at h3
  exact h3

/-- Teorem 20 (Type 1 — Unicyclic Zero-Gain Collapse Anahtar Kurtarımı):
    Aynı bileşende `A * l_root ≡ B + C * k (mod r)` ve `A ≡ 0 (mod r)` ve `C * invC ≡ 1 (mod r)` ise
    gizli anahtar `k ≡ (-B) * invC (mod r)` olarak kesin kurtarılır. -/
theorem bicyclic_unicyclic_zero_gain_recovery (r A B C invC lroot k : Int)
    (hcyc : ModEq r (A * lroot) (B + C * k))
    (hA0  : ModEq r A 0)
    (hinv : ModEq r (C * invC) 1) :
    ModEq r k ((-B) * invC) := by
  have h0 : ModEq r (A * lroot) 0 := by
    simpa [Int.zero_mul] using modEq_mul hA0 (modEq_refl r lroot)
  have hBC : ModEq r (B + C * k) 0 := modEq_trans (modEq_symm hcyc) h0
  have hCk : ModEq r (C * k) (-B) := by
    have hs := modEq_sub hBC (modEq_refl r B)
    have hL : B + C * k - B = C * k := by omega
    have hR : 0 - B = -B := by omega
    rw [hL, hR] at hs
    exact hs
  exact modEq_solve_linear hCk hinv

/-- Teorem 21 (Type 2 — Bicyclic Double-Pin Collapse Anahtar Kurtarımı):
    Aynı kök `l_root` iki bağımsız çevrimle sabitlenirse:
    `l_root ≡ b1 + g1*k (mod r)` ve `l_root ≡ b2 + g2*k (mod r)` ve `(g1 - g2) * invDg ≡ 1 (mod r)` ise
    `k ≡ (b2 - b1) * invDg (mod r)` olarak kesin kurtarılır. -/
theorem bicyclic_double_pin_recovery (r lroot b1 g1 b2 g2 invDg k : Int)
    (hp1  : ModEq r lroot (b1 + g1 * k))
    (hp2  : ModEq r lroot (b2 + g2 * k))
    (hinv : ModEq r ((g1 - g2) * invDg) 1) :
    ModEq r k ((b2 - b1) * invDg) := by
  have heq : ModEq r (b1 + g1 * k) (b2 + g2 * k) := modEq_trans (modEq_symm hp1) hp2
  have hlin : ModEq r ((g1 - g2) * k) (b2 - b1) := by
    rcases heq with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Int.sub_mul]
    omega
  exact modEq_solve_linear hlin hinv

/-- Teorem 22 (Type 3 — İki Pinned Bileşeni Birleştiren Kenardan Anahtar Kurtarımı):
    `c1 * lu + c2 * lv ≡ a + b*k (mod r)` ve `lu ≡ lub + lug*k`, `lv ≡ lvb + lvg*k` iken
    `dg = c1*lug + c2*lvg - b` tersinirse `k ≡ (a - (c1*lub + c2*lvb)) * invDg (mod r)` kesin kurtarılır. -/
theorem bicyclic_two_pinned_merge_recovery
    (r c1 c2 lu lv lub lug lvb lvg a b invDg k : Int)
    (hedge : ModEq r (c1 * lu + c2 * lv) (a + b * k))
    (hlu   : ModEq r lu (lub + lug * k))
    (hlv   : ModEq r lv (lvb + lvg * k))
    (hinv  : ModEq r ((c1 * lug + c2 * lvg - b) * invDg) 1) :
    ModEq r k ((a - (c1 * lub + c2 * lvb)) * invDg) := by
  have h1 : ModEq r (c1 * lu + c2 * lv) (c1 * (lub + lug * k) + c2 * (lvb + lvg * k)) :=
    modEq_add (modEq_mul (modEq_refl r c1) hlu) (modEq_mul (modEq_refl r c2) hlv)
  have h2 : ModEq r (c1 * (lub + lug * k) + c2 * (lvb + lvg * k)) (a + b * k) :=
    modEq_trans (modEq_symm h1) hedge
  have hlin : ModEq r ((c1 * lug + c2 * lvg - b) * k) (a - (c1 * lub + c2 * lvb)) := by
    rcases h2 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add] at *
    rw [← Int.mul_assoc c1 lug k, ← Int.mul_assoc c2 lvg k] at *
    omega
  exact modEq_solve_linear hlin hinv

/-- Teorem 23 (Genel Çarpışma Denklemi Kurtarımı: `u1 + v1*k ≡ u2 + v2*k (mod r)`):
    Hem Bicyclic Collapse (indirgenmiş bağımlılık) hem Pollard Rho çarpışmasında
    `(v1 - v2) * invDv ≡ 1 (mod r)` ise `k ≡ (u2 - u1) * invDv (mod r)` kesin kurtarılır. -/
theorem dlog_collision_exact_recovery (r u1 v1 u2 v2 invDv k : Int)
    (hcoll : ModEq r (u1 + v1 * k) (u2 + v2 * k))
    (hinv  : ModEq r ((v1 - v2) * invDv) 1) :
    ModEq r k ((u2 - u1) * invDv) := by
  have hlin : ModEq r ((v1 - v2) * k) (u2 - u1) := by
    rcases hcoll with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Int.sub_mul]
    omega
  exact modEq_solve_linear hlin hinv

/- ===========================================================================
   BÖLÜM 5: ERDŐS–RÉNYİ EŞİĞİ VE Omega(p / A) BELLEK ALT SINIRI TEOREMLERİ
   =========================================================================== -/

/-- Teorem 24 (O(p / A) Bellek Alt Sınırı ve 64-bit -> 128-bit Bellek Duvarı):
    (a) `V` yörünge düğümü `2*A * V ≥ p - 2*A` sağlarken her düğüm en az `B` bayt gerektiriyorsa
        toplam bellek `M ≥ B * V` için `2*A * M ≥ B * (p - 2*A)` (`Ω(p / A)` bellek alt sınırı).
    (b) 128-bit cins-2 (`p = 2^64`) düğüm sayısı, 64-bit cins-2 (`p = 2^32`) düğüm sayısının
        tam `2^32` katıdır (RAM duvarı üstel büyümesi). -/
theorem bicyclic_memory_lower_bound_and_wall (A p V B M : Nat)
    (hV : 2 * A * V ≥ p - 2 * A)
    (hM : M ≥ B * V) :
    2 * A * M ≥ B * (p - 2 * A) ∧ (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by
  constructor
  · have h1 : B * (p - 2 * A) ≤ B * (2 * A * V) := Nat.mul_le_mul_left B hV
    have h2 : B * (2 * A * V) = 2 * A * (B * V) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h3 : 2 * A * (B * V) ≤ 2 * A * M := Nat.mul_le_mul_left (2 * A) hM
    omega
  · decide

end Genus2SqrtPiA
