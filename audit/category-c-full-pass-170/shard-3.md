# Полный аудит C: блок 3 из 6, 28 заключений

14 декабря 2026 г. • [Реестр на проверенной версии](https://github.com/555tery/quandle-orbit-series/blob/59ff1609cce03f47b285c709886a4a39a57e4366/RESULTS_INDEX_C.md) • 61 ссылка, 50 разных исходных комментариев в #79 и #80.

**8 предложений S, 2 D, 18 остаются C.** S касается выделенной части утверждения, предварительно отличающейся от ближайших найденных предшественников, а не приоритета каждого инструмента. D означает полный вывод из других результатов, не стирающий первоначальные доказательства. Оснований для A, B или E на уровне целого ID не обнаружено.

[Независимая проверка семи записей](shard-3-checks.js): `node shard-3-checks.js` (Node.js 18+, без библиотек). Это конечные вычисления, не проверка всех общих теорем. Для #80 через M(b,n) обозначена свободная метабелева группа ранга b показателя n=pᵏ, через a и f — логарифмы по основанию p порядков скалярного фактора и группы соответственно.

## #79. Пятые степени и случай M(2,16)

### C-199 → C

Точное число слов следует из двух запрещённых продолжений после первых двух букв. В логе 115 уточнение критично: чередование 1,4 проходит старые правила, но даёт пятую степень. При λ=9/5 суммарная плата за удалённые суффиксы около 0,142 < 0,2. Это не доказывает инъективность в полной группе. Для переноса нужна сверка всей связки «рост + оценка метрики /8 + произвольный период» с аналогами в относительной теории малых сокращений, а не только счёт слов.

[#79: лог 114](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240528466) · [#79: лог 115](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240564241) · [Лысёнок](https://www.mathnet.ru/eng/im9475)

### C-200 → C

Вложенность, характер граничного контакта и связное дополнение из клеток ранга 2 остаются обязательными. Лог 117 снимает простоту графа длинных контактов, но не эти условия. Лог 118 не заменяет случай открытой границы и не покрывает автоматически всю полосу 21/20: уже 21/20 > 49/48. Нет полного внутреннего поглощения порогов 16/64, 36/72, 80; перенос D был бы преждевременным.

[#79: лог 115](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240564241) · [#79: лог 116](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240782361) · [#79: лог 117](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240825792) · [Лысёнок](https://www.mathnet.ru/eng/im9475)

### C-201 → C

Из D≤M/48 и M≤3S−3P+3D получаем 45D≤3S−3P. Это объясняет 49/48, но сами взвешенные неравенства требуют суммировать по надуровням с отверстиями и учитывать плохие трёхвалентные вершины Z. Лог 119 заменяет условия бюджетом распределения контактов, а не выводит обе исходные оценки. Сопоставления с общей теорией кривизны пока недостаточно.

[#79: лог 118](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240873175) · [Лысёнок](https://www.mathnet.ru/eng/im9475)

### C-203 → S

В трёхвалентной вершине три противоположных равенства приращений в F₅ вынудили бы приращение равняться нулю. Значит, при равном ранге одна дуга не длиннее p/2; остальные не длиннее p в редуцированной диаграмме. Эйлер даёт L≥5p+(3p/2)Σ(deg−2) по границе. Тестовое слово периода p+2 работает при p≥4, а p=2 вынесен в лог 112. Независимый перебор разбиений с возможным швом для пяти W при p=2,4,6 дал 15 отрицательных тестов, при p≥8 уже 5p>36. У Лысёнка и в оценках больших нечётных показателей нет этой оценки для одного ранга пятых степеней. Это не доказательство бесконечности B(2,5).

[#79: лог 120](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241011193) · [#79: лог 112](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7240395624) · [Лысёнок](https://www.mathnet.ru/eng/im9475) · [Большие нечётные показатели](https://arxiv.org/abs/2611.40101) · [Havas–Wall–Wamsley](https://doi.org/10.1017/S0004972700041137)

### C-204 → S

Существенны инвариантные множители M(2,16)′. Граф известен, а у Бармака, замечание 14, есть оценки и порядок фактора, не полный ответ. Независимо получены 4481 различных строк в 225 координатах нулевых сумм, числа единичных опор 75,29,50,47 и 24 свободных координаты. Отсюда показатель порядка производной группы 29+2·50+3·47+4·24=366; абелианизация даёт ещё 8. Общая формула C-214 не определяет эти множители. Отдельная репликация указана в логе, это не доказательство новизны самого метода.

[#79: лог 121](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7241188122) · [#79: репликация](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7320923915) · [#80: сопоставление](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242694417) · [Barmak, замечание 14](https://arxiv.org/pdf/2003.04392#page=11) · [Woldar, §5](https://doi.org/10.1515/9783110198119.313)

### C-211 → S

У Sidki и соавторов рассматриваются слабое коммутирование соответствующих элементов, дополнительные смешанные соотношения либо три копии абелевой группы. Здесь попарно коммутируют соседние подгруппы в цикле из пяти. В универсальной модели над F₅[T]/(T−1)⁴ независимо проверены все 20 пятых норм; коммутатор имеет коэффициент −T³, и ещё три разности ненулевые. Отличительная часть: точный максимум и класс 7 при r≥2. Класс 12 ограниченной группы у Havas–Wall–Wamsley исключает обе глобальные гипотезы для B(2,5).

[#79: лог 128](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7254084397) · [#79: лог 129](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7254144710) · [Sidki и др., A–D](https://arxiv.org/pdf/2610.07330#page=3) · [Havas–Wall–Wamsley](https://doi.org/10.1017/S0004972700041137)

## #80. Метабелевы группы, нормы и решётки

### C-214 → C

Подстановка p=2, k=4 даёт 374 и согласуется с независимым расчётом, но это одна точка. У Бабанского уже есть пересечение для примитивных прямых, а не все взвешенные слои и графовый дефект. В отличие от C-204, здесь надо сравнить всю схему для двух образующих и произвольной степени простого, в частности центральный дефект и относительные факторы. Полный текст Dark–Newell 1981 не удалось проверить; прежнее ограничение сохраняется.

[#80: лог 1](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7241936769) · [#80: лог 2](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7241978156) · [#80: лог 3](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242040602) · [#80: лог 4](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242120397) · [#80: лог 10](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242483252) · [#80: лог 33](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244580842) · [#80: лог 54](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252690642) · [#80: лог 55](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252751304) · [Barmak, замечание 14](https://arxiv.org/pdf/2003.04392#page=11) · [Dark–Newell, библиография](https://doi.org/10.1007/BF01234373) · [Babanskyy, глубина 3](https://github.com/aconsciousfractal/FCIG-Depth-Three-Smith-Profiles-and-Newton-Minor-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/0807e47a7ad8791a861dcc76e47c70e764f6f3b3/paper/main.tex)

### C-219 → S

Проверена нетривиальная часть прохода 69: для ядра K отображения F→A имеем K=F′Fⁿ, откуда [K,K]Fⁿ=F″Fⁿ. Сжатие при d=pʲ, ℓ=n/d переводит путь порядка o по модулю dA в d/o копий нижнего степенного цикла. Для каждого примитивного нижнего смещения есть подъём с o=d. Смена слова добавляет норму на цикле, непримитивные смещения дают кратные, нулевое исчезает, сдвиги поднимаются через dA. Поэтому сохраняется именно целочисленный образ степенных отношений. У Farb–Hensel примитивность свободного слова другая; общие тождества норм не дают этого спуска.

[#80: лог 8](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242317079) · [#80: лог 5](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242183441) · [Farb–Hensel](https://arxiv.org/abs/1610.08819) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14)

### C-220 → D

Снято прежнее возражение о неполноте вывода. При ранге один ядро вычисления в ζₙ состоит из периодических массивов; нормы нетривиальных подгрупп спускаются на предыдущую глубину. Поэтому aₖ(1)=kφ(n)+aₖ₋₁(1). При n=4 из C-235/236, t₂(0)=1, t₂(1)=5−2=3 следует a₂=2ᵇ+1+2b+binom(b,2). По C-230 имеем 2J²=0, значит dim 2B≤b+1. Кубические нормы осей и пар дают X³=0, X²Y=XY², откуда X²Y²=0. В кубе тройки три члена равны, значит X²YZ=0. Остаётся не более 2ᵇ+b+binom(b,2) мономов, ровно нижняя граница dim B/2B. Связи полны. Подстановка в C-219 и лог 6 даёт предпоследний слой.

[#80: лог 9](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242349221) · [#80: лог 36](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244959547) · [#80: лог 37](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245140249) · [#80: лог 35](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244864470) · [#80: лог 38](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245313688) · [#80: лог 28](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243793589) · [#80: лог 8](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242317079) · [#80: лог 6](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242215792) · [Gupta–Newman, стр. 1323](https://doi.org/10.4153/CJM-1968-131-5)

### C-221 → C

Рациональность рядов для OI-модулей у Нагеля не даёт саму решётку степенных отношений с носителями ≤n+1 и не отождествляет образ путей в H₂. Лог 11 работает с коэффициентными оценками над кольцом, не только полем. Обратно, C-235 заменяет рациональность более сильной спектральной формой, но не покрывает эти конструкции. Самостоятельность всей связки не установлена.

[#80: лог 10](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242483252) · [#80: лог 11](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242554334) · [Nagel, OI-модули](https://arxiv.org/abs/2006.13083)

### C-222 → D

Итерирование aₖ=pᵇaₖ₋₁+tₖ даёт главный член при r=1 и остаток с основаниями не больше pᵏ⁻² и степенью ≤n−2. По C-221 в f добавляются множитель b−1 и поправки степеней ≤n−1 и n. При k=2 старшие коэффициенты C-236 равны 1 и n−2. Проверен край p=2: binom(2,1)/2=1 и binom(4,2)/2−1=2. Это полное поглощение позднейшими результатами, не отказ от первоначальной работы.

[#80: лог 12](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242670228) · [#80: лог 13](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242771228) · [#80: лог 14](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242803910) · [#80: лог 10](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242483252) · [#80: лог 11](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242554334) · [#80: лог 36](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244959547) · [#80: лог 37](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245140249) · [#80: лог 35](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244864470) · [#80: лог 38](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245313688)

### C-223 → C

Унимодулярная замена Ньютона не означает, что нормы можно поляризовать произвольными элементами идеала аугментации. В F₂[C₈³] функционал на мономах 124, 116, 125, 215 независимо проверен на 262144 парах «сдвиг, смещение»: везде ноль, на (Z+XY)⁷ единица. Для вывода о приоритете пары «цифровые границы + строгость» не хватает сравнения с прежними теоремами об идеалах циклотомических норм; текст Bachmuth–Mochizuki не установлен полностью.

[#80: лог 15](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242830440) · [#80: лог 16](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242876336) · [Bachmuth–Mochizuki, библиография](https://doi.org/10.1090/S0002-9904-1966-11623-3) · [Gupta–Newman, стр. 1323](https://doi.org/10.4153/CJM-1968-131-5)

### C-225 → S

В рукописях Бабанского уже имеется перенос для невзвешенных примитивных прямых. Здесь при t≥2 равенство для t верхних порядков эквивалентно равенству для t−1 на глубине k−2 по свободному расширению. Для t=1 и k≥3 мешает член степени m−p вместо ≥m−1. Отсюда точный порог ceil(k/2) на плоскости; в старших рангах только достаточность. Независимое исключение на C₈³ даёт длины 239/239/233/233 для примитивных, глобального переноса, всех норм и двух верхних порядков. Отличительная часть: резкость взвешенного порога и отказ глобального переноса, а не примитивная рекурсия.

[#80: лог 18](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243056988) · [Babanskyy, глубина 2](https://github.com/aconsciousfractal/FCIG-Depth-Two-Smith-Profiles-and-Carry-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/481d4746706bf0f3cc553027f85066a8dd5bdb81/paper/main.tex) · [Babanskyy, глубина 3](https://github.com/aconsciousfractal/FCIG-Depth-Three-Smith-Profiles-and-Newton-Minor-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/0807e47a7ad8791a861dcc76e47c70e764f6f3b3/paper/main.tex) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14)

### C-226 → C

Скалярную регулярную часть объясняют свободные орбиты, но для графа требуется естественность сжатия образа степенных путей относительно действия Зингера. Сечение на словах не обязано иметь конечный порядок, поэтому лог 21 использует фильтрацию якобиана Фокса. Сумма весов даёт известную длину и не подтверждает каждый вес; требуется отдельное сравнение с модульными характерами метабелевых групп простого показателя.

[#80: лог 20](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243126206) · [#80: лог 21](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243171024) · [Farb–Hensel](https://arxiv.org/abs/1610.08819) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14)

### C-227 → C

I⊂R∩nO даёт только нижнюю оценку. Равенство последнего слоя требует (I:pᵏ⁻¹)=R∩pO, не равенства решёток. Проверки циклотомического ранга под C-228 подтверждают лишь одну сторону. Нужна отдельная проверка конечного критерия при b=φ(n) и специальных совпадений; общая гипотеза не доказана.

[#80: лог 22](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243249440) · [#80: лог 23](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243328344) · [#80: лог 28](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243793589) · [#80: лог 32](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244415132) · [Babanskyy, глубина 2](https://github.com/aconsciousfractal/FCIG-Depth-Two-Smith-Profiles-and-Carry-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/481d4746706bf0f3cc553027f85066a8dd5bdb81/paper/main.tex) · [Beelen–Datta–Ghorpade](https://arxiv.org/abs/1801.09139)

### C-228 → S

Классический проективный идеал даёт H_d по первой цифре, а у Łaba–Trainor и Двира получены оценки ранга полных матриц. Отличие здесь в точной поправке по второй цифре при N≤4p: bH_(r+1)−H_(r+2) с вычитанием binom(b,2) при r=p−1. Треугольные сизигии устраняют пограничный случай r=p. Независимо вычислены ранги исходных коэффициентов binom(a·x,j) для всех 54 отсечений в пяти наборах (p,n,b): (2,8,2), (2,8,3), (3,9,2), (3,9,3), (5,25,2). Все совпали. Это не утверждение о насыщении из C-227.

[#80: лог 24](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243397661) · [#80: лог 25](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243499295) · [#80: лог 32](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244415132) · [Dvir, теорема 1.2](https://arxiv.org/pdf/2604.25822#page=2) · [Łaba–Trainor, теоремы 1.3–1.4](https://arxiv.org/pdf/2403.05719#page=3) · [Beelen–Datta–Ghorpade](https://arxiv.org/abs/1801.09139) · [Babanskyy, глубина 2](https://github.com/aconsciousfractal/FCIG-Depth-Two-Smith-Profiles-and-Carry-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/481d4746706bf0f3cc553027f85066a8dd5bdb81/paper/main.tex)

### C-229 → C

Классическое тождество γ₅⁴=1 ограничивает носитель четырьмя метками. Значение D₃(4)=2232−12−1529−620=71 получено вычитанием из опубликованного порядка, а не завершённым прогоном mod 8. Разности дают 6,8,3. Внешний порядок не определяет D₁,D₂ и разность с циклотомическим образом; эти два независимых входа и общая оценка требуют проверки.

[#80: лог 27](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243706065) · [Newell–Dark, стр. 295, 300](https://publi.math.unideb.hu/paper/3834/download/10_5486_PMD_1988_35_3-4_15.pdf)

### C-230 → C

Тождества Gupta–Newman объясняют pJᵉ и JᵉJ_top, но не все коэффициенты a,h при n=9. Лог 28 вычисляет два разных пространства для I и JI, включая перенос при переполнении степеней. Проверка только старшего h или полной длины не восстанавливает промежуточные ранги. Нужна независимая сверка этих пространств, особенно на ширинах 4–8.

[#80: лог 28](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243793589) · [Gupta–Newman, стр. 1323](https://doi.org/10.4153/CJM-1968-131-5)

### C-233 → C

Из p(N_g−N_(gᵖ))=0 в коинвариантах немедленно следует элементарность ядра, но не старшая полоса h. Ранг ортогональности даёт нижнюю оценку, а не всю размерность. Для переноса нужна сверка именно ядра нормированной карты и высоких носителей, а не только известных оценок матриц через начало координат.

[#80: лог 31](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244208044) · [Dvir, теорема 1.2](https://arxiv.org/pdf/2604.25822#page=2) · [Łaba–Trainor, теоремы 1.3–1.4](https://arxiv.org/pdf/2403.05719#page=3)

### C-234 → C

Шапиро объясняет вклад H₁ подгрупп, однако для единой формулы надо отождествить его с классами степенных цепей, а затем отделить кручение K_A от кручения до взятия коинвариантов. Формула через треугольный оператор u и точная первая прослойка не следуют из одних тождеств Брауэра. Равенство pT_A=0 в примерах не общая теорема.

[#80: лог 34](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244708934) · [#80: лог 35](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244864470) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14)

### C-235 → S

Рациональность OI не определяет ни основания, ни точные степени. На двух копиях группы отображение в I′/I только линейно. Произвольные сдвиги произведения склонов, кратных p, уничтожаются почленно, остальные дают суммы норм. Попарные разности между семействами обратимы, откуда Mⁿ⁻¹ в ядре. Удаление координат ограничивает ширину, циклотомический функционал доказывает достижение n−2. Именно точная степень и спектр отличают результат от оценок гиперплоскостей и общей рациональности. Полной элементарной формулы для всех коэффициентов нет.

[#80: лог 36](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244959547) · [#80: лог 37](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245140249) · [Nagel, OI-модули](https://arxiv.org/abs/2006.13083) · [Dvir, теорема 1.2](https://arxiv.org/pdf/2604.25822#page=2) · [Łaba–Trainor, теоремы 1.3–1.4](https://arxiv.org/pdf/2403.05719#page=3) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14)

### C-236 → S

Стандартный базис Бира не определяет, какая часть останется после наложения норм и степенных путей. На верхнем носителе в двоичном случае пары дополнительных частей дают binom(n−2,n/2−1)/2, тогда как для графа нужны коцепи на графе Джонсона и вычитание одномерного степенного образа. При нечётных p ответы 1 и n−2. Непосредственное исключение в сжатой модели для n=4,8,9 дало 1,10,1. Это проверка скалярной модели, а не повтор всего графового доказательства.

[#80: лог 35](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244864470) · [#80: лог 37](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245140249) · [#80: лог 38](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245313688) · [Базис Бира, теорема 8](https://arxiv.org/abs/1612.08124) · [Dvir, теорема 1.2](https://arxiv.org/pdf/2604.25822#page=2) · [Gupta–Newman, стр. 1323](https://doi.org/10.4153/CJM-1968-131-5) · [#80: лог 36](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244959547)

### C-237 → C

Лог 70 добавляет к скалярным данным свёртку степенных образов. Одни лишь старшие коэффициенты согласованы: 10=binom(6,3)/2 и 34=binom(8,4)/2−1. Полная длина C-05 не восстанавливает каждое из a,h,d, так что обратный перенос был бы круговым. Полные ранги низших носителей не воспроизведены независимо.

[#80: лог 37](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245140249) · [#80: лог 70](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7259871972) · [Newell–Dark, стр. 295, 300](https://publi.math.unideb.hu/paper/3834/download/10_5486_PMD_1988_35_3-4_15.pdf)

### C-238 → C

В логе 39 было только 0≤εₖ; строгая нижняя граница появляется в логе 40 благодаря дополнительному функционалу. При n=8 пределы сходятся к 1, при n=16 нет. Верхняя оценка через симплициальные границы не доказывает равенство. Для приоритета нужно сравнение полной двоичной поправки и нечётного нижнего члена, не просто размерности симметрического квадрата.

[#80: лог 39](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245400600) · [#80: лог 40](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245484095) · [Базис Бира, теорема 8](https://arxiv.org/abs/1612.08124)

### C-239 → C

Удаление уровня m+p−2 вычитает число нулевых столбцов лишь в первой полосе отсечения. Остаётся самостоятельной оценка g_s=s через ограничение рангов в базисе Бира и формула блужданий до отсечения. Не установлено, что прежние модульные разложения дают одновременно обе полосы. g_s — минимальная градуированная часть, не полный c_s.

[#80: лог 39](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245400600) · [#80: лог 40](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245484095) · [Базис Бира, теорема 8](https://arxiv.org/abs/1612.08124)

### C-240 → C

Обычная норма H и норма с отмеченным путём принципиально различны: у второй граница зависит от смещения. Лог 49 использует сравнение с подъёмами слов, а не только перенос из C-225. Из общего соответствия норм и характеров не вытекает точный показатель примитивной решётки циклов. Не найдено полного сравнения отмеченной версии с разрешениями модулей отношений.

[#80: лог 41](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245861827) · [#80: лог 42](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245938976) · [#80: лог 49](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7251953653) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14) · [Babanskyy, глубина 3](https://github.com/aconsciousfractal/FCIG-Depth-Three-Smith-Profiles-and-Newton-Minor-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/0807e47a7ad8791a861dcc76e47c70e764f6f3b3/paper/main.tex)

### C-241 → C

Проекция по старшей степени при k=2 не равна всему остатку: в n=4 нужно ещё постоянное по слоям подпространство. Ранги полного и проходящего через ноль инцидента у Двира и Łaba–Trainor не учитывают именно этот выбор примитивных строк и всех столбцов с последующей редукцией. Нет полного вывода остаточной формулы и верхней оценки из этих работ; насыщение над кольцом целых не предполагается.

[#80: лог 41](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245861827) · [#80: лог 42](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7245938976) · [Łaba–Trainor, теоремы 1.3–1.4](https://arxiv.org/pdf/2403.05719#page=3) · [Dvir, теорема 1.2](https://arxiv.org/pdf/2604.25822#page=2)

### C-243 → C

Локальная диагонализация последней цифры над кольцом целых не определяет глобальное склеивание Zₚ-решёток. Нормированный след выбирает коэффициент при нулевой степени в относительном базисе и даёт фактор, а не изоморфизм со всем нижним уровнем. Сравнение точного показателя склеивания с общими результатами о целочисленных преобразованиях Фурье остаётся неполным; длина ядра следа не найдена.

[#80: лог 44](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246106365) · [#80: лог 45](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7246224269) · [Biasse и др., §2.3](https://arxiv.org/pdf/2002.12332#page=14) · [Babanskyy, глубина 3](https://github.com/aconsciousfractal/FCIG-Depth-Three-Smith-Profiles-and-Newton-Minor-Geometry-for-Affine-Hjelmslev-Radon-Incidence/blob/0807e47a7ad8791a861dcc76e47c70e764f6f3b3/paper/main.tex)


