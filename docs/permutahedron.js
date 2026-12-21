// The same 24 vertices and 18 lateral squares in both realizations.
(() => {
  const host = document.getElementById("moore-viewer");
  if (!host) return;

  const sub = "₀₁₂₃";
  // Cyclic order around a section. The last three edges run against the cycle.
  const columns = "abdfec";
  const sides = "krvzul";
  const levels = [0, 1, 2, 3];
  const cycle = [0, 1, 2, 3, 4, 5];
  const index = (i, j) => 6 * i + j % 6;
  const ring = i => cycle.map(j => index(i, j));
  const section = i => "B" + sub[i];
  const isIntermediate = id => id===section(1) || id===section(2);
  const prism = i => "p" + sub[i];
  const sectionColors = {1: "var(--section-one)", 2: "var(--section-two)"};

  // Inverse permutation coordinates in the sum-zero hyperplane. The last
  // coordinate depends only on the position of w. Aligning the other two
  // coordinates with B₀ turns each band into an upright prism.
  function project(word) {
    const [q, r, s, w] = Array.from("qrsw", c => word.indexOf(c));
    return [(q-r) / Math.sqrt(2), (q+r-2*s) / Math.sqrt(6), (4*w-6) / Math.sqrt(12)];
  }

  const words = ["qrs", "rqs", "rsq", "srq", "sqr", "qsr"];
  const vertices = levels.flatMap(i => words.map((order, j) => {
    const word = order.slice(0, 3-i) + "w" + order.slice(3-i);
    const [x, y, z] = project(word);
    const [u, v] = project(order + "w");
    // Choose the prism radius so the two shapes occupy similar screen areas.
    return {name: columns[j] + sub[i], word, i,
            permutahedron: [x,y,z], prism: [1.22*u,1.22*v,z]};
  }));

  // Each column contains a hexagon split across two bands and one
  // naturality square. The long edges in B₁ and B₂ are the six splits.
  const faces = [], edges = [];
  const items = new Map();
  function item(id, title, description, term) {
    items.set(id, {title, description, term});
  }
  item("", "Four sections, three prisms");

  const edgeTerms = {
    k: ["Kqr sw", "Kqr ws", "hex-k .diagonal", "cong w qrs≡rqs"],
    l: ["cong rfq rsw≡srw", "cong rfq (hex-l .diagonal)",
        "cong rfq (cong w⁺ rs≡sr)", "cong w (cong rfq↑ rs≡sr)"],
    r: ["cong rfr qsw≡sqw", "cong rfr (hex-r .diagonal)",
        "cong rfr (cong w⁺ qs≡sq)", "cong w (cong rfr↑ qs≡sq)"],
    u: ["Kqs rw", "Kqs wr", "hex-u .diagonal", "cong w qsr≡sqr"],
    v: ["Krs qw", "Krs wq", "hex-v .diagonal", "cong w rsq≡srq"],
    z: ["cong rfs qrw≡rqw", "cong rfs (hex-z .diagonal)",
        "cong rfs (cong w⁺ qr≡rq)", "cong w (cong rfs↑ qr≡rq)"]
  };
  const naturality = {
    k: "Kqr (sw≡ws i)", u: "Kqs (rw≡wr i)", v: "Krs (qw≡wq i)",
    l: "cong (λ z → Kqw z i) rs≡sr", r: "cong (λ z → Krw z i) qs≡sq",
    z: "cong (λ z → Ksw z i) qr≡rq"
  };
  const verticalTerms = [
    ["rfq", "rfr⁺", "sw≡ws", "rws≡wrs", "Kqw rs"],
    ["rfr", "rfq↑", "sw≡ws", "qws≡wqs", "Krw qs"],
    ["rfr", "rfs⁺", "qw≡wq", "swq≡wsq", "Krw sq"],
    ["rfs", "rfr↑", "qw≡wq", "rwq≡wrq", "Ksw rq"],
    ["rfs", "rfq↑", "rw≡wr", "qwr≡wqr", "Ksw qr"],
    ["rfq", "rfs⁺", "rw≡wr", "swr≡wsr", "Kqw sr"]
  ];
  const endpoints = (a,b) => vertices[a].name + " → " + vertices[b].name;
  const pair = (a,b) => vertices[a].word + " → " + vertices[b].word;
  // List the mapped edges before the connectors, as in Hexagon.
  for (const side of "lrzkuv") {
    const j = sides.indexOf(side), split = j % 2 ? 1 : 2;
    const hex = "hex-" + side, nat = "nat-" + side;
    const diagonal = side + sub[split], natBand = split === 1 ? 3 : 1;
    item(hex, "Hexagonal face: " + hex, "Its squares lie in " + prism(split) + " and " +
         prism(split+1) + ". Their shared edge is " + diagonal + ".",
         edgeTerms[side][split]);
    item(nat, "Square face: " + nat, "Edge " + side + " varies in " +
         prism(natBand) + " by naturality.", naturality[side]);
    for (const i of levels) {
      let a = index(i,j), b = index(i,j+1);
      if (j >= 3) [a,b] = [b,a];
      const id = side + sub[i];
      const isDiagonal = i===split;
      item(id, (isDiagonal ? "Diagonal " : "Edge ") + id + ": " + endpoints(a,b),
           pair(a,b) + (isDiagonal ? " across " + hex : " in " + section(i)), edgeTerms[side][i]);
      edges.push({id, a, b, level:i, diagonal:isDiagonal, hex});
      if (i===3) continue;

      const band = i+1, square = band-split+1;
      const isHex = square===1 || square===2;
      faces.push({id:isHex ? hex : nat, band, square:isHex ? square : 0,
        nodes:[index(i,j),index(i+1,j),index(i+1,j+1),index(i,j+1)]});
      const start = index(i,j), end = index(i+1,j);
      const [outer,inner,swap,middle,last] = verticalTerms[j];
      const term = ["cong (λ x → " + outer + " (" + inner + " x)) " + swap,
                    "cong " + outer + " " + middle, last][i];
      const name = endpoints(start,end);
      item(name, "Edge: " + name, pair(start,end) + " in " + prism(band), term);
      edges.push({id:name,a:start,b:end});
    }
  }

  for (const i of levels) {
    const id = section(i);
    const term = ["B₀ = p₁ i0", "p₁ i1 = B₁ = p₂ i0", "p₂ i1 = B₂ = p₃ i0", "B₃ = p₃ i1"][i];
    const kind = isIntermediate(id) ? "Intermediate section: " : "Hexagonal face: ";
    item(id, kind + id, ["Initial hexagon", "First intermediate hexagon",
         "Second intermediate hexagon", "Final hexagon, the image of B under w"][i], term);
  }
  const maps = {q:"rfq", r:"rfr", s:"rfs", w:"w"};
  for (const v of vertices) {
    const [x,y] = v.word;
    const suffix = "qrsw".indexOf(x)<"qrsw".indexOf(y) ? "⁺" : "↑";
    item(v.name, "Vertex: " + v.name + " = " + v.word, "Vertex " + v.name[0] +
         " of " + section(v.i), maps[x] + " (" + maps[y] + suffix + " " + v.word.slice(2) + ")");
  }

  const $ = sel => host.querySelector(sel);
  const scene = $(".scene");
  const boundary = $("[name=boundary]");
  const showEdges = $("[name=edges]"), showVertices = $("[name=vertices]");
  const diagonals = $("[name=diagonals]");
  const scaleInput = $("[name=scale]");
  const declarations = JSON.parse(document.getElementById("declarations").textContent);
  host.querySelectorAll("[data-decl]").forEach(a => a.href = declarations[a.dataset.decl]);
  const showSections = $("[name=sections]");
  const shapeButtons = host.querySelectorAll("[data-shape]");
  const choices = [...items.keys()];

  // The bounding sphere fits at every rotation. Leave room for the
  // highlighted vertices and a small gap at the edge of the scene.
  const {width, height} = scene.viewBox.baseVal;
  const availableRadius = Math.min(width, height)/2 - 12;
  function fitScale(shape) {
    const radius = Math.max(...vertices.map(v => Math.hypot(...v[shape])));
    return availableRadius/radius;
  }
  const maxScale = {permutahedron: fitScale("permutahedron"), prism: fitScale("prism")};

  // The leftmost restriction is outermost. Inserting a smaller face on
  // its left increments its index once. The fourth restriction is face zero.
  const arity = {q:"ε", r:"ω", s:"θ", w:"α"};
  function faceIndex(word, letter) {
    const prefix = word.slice(0, word.indexOf(letter));
    const shift = [...prefix].filter(x => "qrsw".indexOf(x) > "qrsw".indexOf(letter)).length;
    return letter + (shift ? "+"+shift : "");
  }

  function composition(n) {
    const {word} = vertices[n];
    const terms = [...word].map(x =>
      `<span class="delta"><i>δ</i><sup>${arity[x]}</sup><sub>${faceIndex(word,x)}</sub></span>`);
    return `<span class="formula math">${terms.join(" ∘ ")}</span>`;
  }

  function swap(edge) {
    // A diagonal can exchange non-adjacent letters. Its witness is the
    // middle path of a hexagon, not a single face commutation.
    if (edge.diagonal) return edge.id;
    const {word} = vertices[edge.a];
    const pos = [...word].findIndex((x,i) => vertices[edge.b].word[i]!==x);
    const high = word[pos], low = word[pos+1];
    return `δδ(${faceIndex(word,low)}, ${faceIndex(word,high)})`;
  }

  // Each face has two directed paths with common endpoints. The same
  // paths drive both the edge highlights and the flat boundary diagram.
  const routes = new Map();
  function path(...nodes) {
    return nodes.slice(1).map((b,i) => edges.find(e => e.a===nodes[i] && e.b===b));
  }
  for (const i of levels) {
    const [a,b,d,f,e,c] = ring(i);
    routes.set(section(i), [path(a,c,e,f),path(a,b,d,f)]);
  }
  for (const j of cycle) {
    const left = j<3 ? j : j+1, right = j<3 ? j+1 : j;
    for (const kind of ["hex-","nat-"]) {
      const id = kind+sides[j];
      const strips = faces.filter(f => f.id===id);
      const rows = [strips[0].band-1, ...strips.map(f => f.band)];
      const l = rows.map(i => index(i,left)), r = rows.map(i => index(i,right));
      routes.set(id, [path(...l,r.at(-1)),path(l[0],...r)]);
    }
  }

  const routeColors = ["var(--first)", "var(--second)"];
  function diagram(id, paths) {
    const isHex = paths[0].length===3;
    const width = isHex ? 664 : 680, height = width/2;
    let html = "", lines = "";
    const position = (x,y) => `left:${100*x/width}%;top:${100*y/height}%`;
    const comparison = (direction, x = width/2) =>
      `<span class="mark ${direction}" aria-hidden="true" style="${position(x,height/2)}">⇓</span>`;
    const vertex = (n,x,y) =>
      `<button data-id="${vertices[n].name}" style="${position(x,y)}"
          aria-label="${items.get(vertices[n].name).title}">
        ${composition(n)}<span class="order">${vertices[n].word}</span></button>`;
    const arrow = (x,y,X,Y,color,dash="",inset=0) => {
      // Shorten both ends along the edge to clear the vertex labels.
      const dx = (X-x)*inset, dy = (Y-y)*inset;
      x += dx; y += dy;
      X -= dx; Y -= dy;
      const angle = Math.atan2(Y-y,X-x)*180/Math.PI;
      lines += `<path d="M${x} ${y} L${X} ${Y}" stroke="${color}" stroke-width="2" stroke-dasharray="${dash}"/>
        <path d="M0 0 -9 -4 -9 4Z" transform="translate(${X} ${Y}) rotate(${angle})" fill="${color}"/>`;
    };
    const edgeLabel = (edge,r,x,y) =>
      `<button class="edge ${r ? "second" : "first"}" data-id="${edge.id}"
         style="${position(x,y)}" aria-label="${items.get(edge.id).title}${edge.diagonal ? "" : ", " + swap(edge)}">
         <span class="math">${swap(edge)}</span><span class="edge-id">${edge.id}</span></button>`;

    const middle = edges.find(e => e.diagonal && e.hex===id);
    const middleLabel = () =>
      `<button class="diagonal" data-id="${middle.id}" aria-label="${items.get(middle.id).title}"
         style="${position(width/2,height/2)}">${middle.id}</button>`;
    if (middle && shape==="prism") {
      // The three vertical edges are the initial path, the shared diagonal
      // and the final path. Each square spans one prism band.
      const [[l,u,z],[k,r,v]] = paths;
      const xs = [128,332,536], y1 = 64, y2 = height-y1;
      const colors = [routeColors[1],"var(--diagonal)",routeColors[0]];
      [k,middle,z].forEach((edge,i) => {
        const x = xs[i];
        html += vertex(edge.a,x,y1) + vertex(edge.b,x,y2);
        arrow(x,y1+30,x,y2-30,colors[i],edge.diagonal ? "6 5" : "");
      });
      html += edgeLabel(k,1,xs[0],height/2) + middleLabel() + edgeLabel(z,0,xs[2],height/2);
      [[l,r],[u,v]].forEach(([top,bottom],i) => {
        const x = (xs[i]+xs[i+1])/2;
        arrow(xs[i]+84,y1,xs[i+1]-84,y1,routeColors[0]);
        arrow(xs[i]+84,y2,xs[i+1]-84,y2,routeColors[1]);
        html += edgeLabel(top,0,x,23) + edgeLabel(bottom,1,x,height-23) + comparison("right",x);
      });
    } else if (isHex) {
      const xs = [88,211,453,576], cy = height/2, rows = [64,height-64];
      html += vertex(paths[0][0].a,xs[0],cy) + vertex(paths[0][2].b,xs[3],cy);
      paths.forEach((route,r) => {
        const ys = [cy,rows[r],rows[r],cy];
        html += vertex(route[0].b,xs[1],ys[1]) + vertex(route[1].b,xs[2],ys[2]);
        route.forEach((edge,i) => {
          arrow(xs[i],ys[i],xs[i+1],ys[i+1],routeColors[r],
                edge.diagonal ? "5 4" : "",i===1 ? 1/3 : 1/4);
          html += edgeLabel(edge,r,[81,332,583][i],cy+(i===1 ? 142 : 62)*(r ? 1 : -1));
        });
      });
      if (middle && diagonals.checked) {
        arrow(xs[1],rows[0],xs[2],rows[1],"var(--diagonal)","6 5",1/8);
        html += comparison("right",xs[1]) + comparison("right",xs[2]) + middleLabel();
      } else html += comparison("down");
    } else {
      // The first composite goes right then down. The other goes down then right.
      const [[top,right],[left,bottom]] = paths;
      const y1 = 70, y2 = height-y1;
      html += vertex(top.a,190,y1) + vertex(top.b,490,y1)
            + vertex(left.b,190,y2) + vertex(bottom.b,490,y2);
      arrow(274,y1,406,y1,routeColors[0]);
      arrow(490,y1+38,490,y2-38,routeColors[0]);
      arrow(190,y1+38,190,y2-38,routeColors[1]);
      arrow(274,y2,406,y2,routeColors[1]);
      html += edgeLabel(top,0,340,34) + edgeLabel(right,0,590,height/2)
            + edgeLabel(left,1,90,height/2) + edgeLabel(bottom,1,340,height-34);
      html += comparison("down");
    }
    const sectionStyle = middle && showSections.checked
      ? `style="--diagonal: ${sectionColors[middle.level]}"` : "";
    return `<div class="graph ${isHex ? "hexagon-diagram" : "square-diagram"}" ${sectionStyle}>
      <svg viewBox="0 0 ${width} ${height}" preserveAspectRatio="none" aria-hidden="true">${lines}</svg>${html}</div>`;
  }

  const sourceVertex = index(0,0), targetVertex = index(3,3);
  $(".overview .endpoints").innerHTML =
    `<span>Source ${vertices[sourceVertex].word}</span>${composition(sourceVertex)}
     <span>Target ${vertices[targetVertex].word}</span>${composition(targetVertex)}`;

  function details(id) {
    const paths = routes.get(id);
    if (paths) {
      const rows = paths.map((route,r) =>
        `<div class="math route ${r ? "second" : "first"}">${route.map(e =>
          `<span>${swap(e)}</span>`).join(" · ")}</div>`).join("");
      const start = paths[0][0].a, end = paths[0].at(-1).b;
      return `<div class="routes">${rows}</div>
        <div class="endpoints"><span>Source</span>${composition(start)}
          <span>Target</span>${composition(end)}</div>` + diagram(id,paths);
    }
    const edge = edges.find(e => e.id===id);
    if (edge) {
      return `<div class="swap">${composition(edge.a)}
        <span class="arrow math"><span>${swap(edge)}</span></span>
        ${composition(edge.b)}</div>`;
    }
    const n = vertices.findIndex(v => v.name===id);
    if (n>=0) {
      const neighbors = edges.filter(e => (e.a===n || e.b===n) && !e.diagonal);
      return `<div class="point">${composition(n)}</div><p>Incident edges</p><div class="steps">${neighbors.map(e =>
        `<button data-id="${e.id}"><small>${e.id}</small><span class="math">${swap(e)}</span>
        ${e.a===n ? "→" : "←"} ${composition(e.a===n ? e.b : e.a)}</button>`).join("")}</div>`;
    }
    return "";
  }

  let selected, yaw, pitch, shape;
  function describe() {
    const info = items.get(selected);
    $(".inspector h2").textContent = info.title;
    $(".overview").hidden = !!selected;
    const source = info.term ? `<div class="source"><span>Agda</span><code>${info.term}</code></div>` : "";
    $("#detail").innerHTML = selected ? `<p>${info.description}</p>${details(selected)}${source}` : "";
  }

  function choose(id) {
    selected = id;
    if (isIntermediate(id)) showSections.checked = true;
    if (edges.some(e => e.id===id && e.diagonal)) diagonals.checked = true;
    describe();
    draw();
  }

  function reset() {
    yaw = -1.86;
    pitch = .42;
    showSections.checked = false;
    shape = "permutahedron";
    scaleInput.value = 100;
    boundary.checked = showEdges.checked = showVertices.checked = true;
    diagonals.checked = false;
    choose("");
  }

  function rotate(dx,dy) {
    yaw -= dx;
    pitch = Math.max(-Math.PI/2,Math.min(Math.PI/2,pitch+dy));
    draw();
  }

  function draw() {
    const pressed = (btn,on) => btn.setAttribute("aria-pressed",String(on));
    shapeButtons.forEach(b => pressed(b,shape===b.dataset.shape));

    const scale = maxScale[shape]*scaleInput.valueAsNumber/scaleInput.max;
    const points = vertices.map(vertex => {
      const [x,y,z] = vertex[shape];
      const depth = x*Math.sin(yaw) + y*Math.cos(yaw);
      return [scale*(x*Math.cos(yaw)-y*Math.sin(yaw)),
              scale*(depth*Math.sin(pitch)-z*Math.cos(pitch))];
    });

    const litSection = i => showSections.checked && (i===1 || i===2);
    const selectedNodes = new Set();
    const highlights = new Map();
    routes.get(selected)?.forEach((path,r) => path.forEach(edge => {
      highlights.set(edge.id,routeColors[r]);
      selectedNodes.add(edge.a);
      selectedNodes.add(edge.b);
    }));
    const frontNodes = new Set(), frontEdges = new Set();
    const key = (a,b) => Math.min(a,b)*24 + Math.max(a,b);
    // Each band is convex. Classify outward faces by projected winding.
    function front(nodes) {
      const [a,b,c] = nodes.map(n => points[n]);
      const visible = (b[0]-a[0])*(c[1]-a[1]) > (b[1]-a[1])*(c[0]-a[0]);
      if (visible) nodes.forEach((n,j) => {
        frontNodes.add(n);
        frontEdges.add(key(n,nodes[(j+1)%nodes.length]));
      });
      return visible;
    }
    const xy = n => points[n].join(",");
    const polygon = (nodes,fill,opacity,id="") =>
      `<polygon points="${nodes.map(xy).join(" ")}" fill="${fill}" fill-opacity="${opacity}" ` +
      (id ? `data-id="${id}"/>` : 'pointer-events="none"/>');
    let back = "", shell = "", sections = "", lines = "", traces = "", dots = "";
    for (const f of faces) {
      const visible = front(f.nodes);
      const picked = selected===f.id;
      if ((!visible && !picked) || !boundary.checked) continue;
      const tint = picked ? "var(--chosen)" : f.square ? "var(--hex)" : "var(--square)";
      const opacity = picked ? .28 : .34;
      shell += polygon(f.nodes,tint,opacity,visible ? f.id : "");
    }
    for (const i of [0,3]) {
      const cap = ring(i);
      if (i===3) cap.reverse();
      const visible = front(cap), picked = selected===section(i);
      if ((visible || picked) && boundary.checked) {
        shell += polygon(cap,picked ? "var(--chosen)" : "var(--hex)",
                         picked ? .28 : .34, visible ? section(i) : "");
      }
    }

    // Only the two end caps are exterior faces. B₁ and B₂ cut through
    // the solid, so draw them independently of boundary visibility.
    const bottomFirst = pitch>0 ? [...levels].reverse() : levels;
    for (const i of bottomFirst) {
      if (!litSection(i)) continue;
      const opacity = selected===section(i) ? .47 : .32;
      sections += polygon(ring(i),sectionColors[i],opacity,boundary.checked ? "" : section(i));
    }

    for (const e of edges) {
      const {id,a,b,level,diagonal} = e;
      const visible = frontEdges.has(key(a,b));
      const picked = id===selected;
      const lit = litSection(level);
      if (diagonal && !diagonals.checked && !picked) continue;
      if (!showEdges.checked && !diagonal) continue;
      if (picked) { selectedNodes.add(a); selectedNodes.add(b); }
      const trace = highlights.get(id);
      const strong = picked || trace || lit;
      const color = picked ? "var(--chosen)" : trace || (lit ? sectionColors[level] :
                    diagonal ? "var(--diagonal)" : "var(--text)");
      const alpha = strong || visible ? 1 : .22;
      const width = picked ? 4 : trace ? 3.2 : strong ? 2.5 : 1.55;
      const path = "M"+xy(a)+"L"+xy(b);
      const [x,y] = points[a], [u,v] = points[b];
      const cx=(x+u)/2, cy=(y+v)/2;
      const size = picked || trace ? 1.05 : .72;
      const stroke = (ink,weight) => `<path d="${path}" fill="none" stroke="${ink}" stroke-width="${weight}"
         stroke-dasharray="${diagonal ? "5 4" : "none"}"/>`;
      let line = strong ? stroke("var(--page)",width+1.4) : "";
      line += stroke(color,width);
      if (Math.hypot(u-x,v-y)>14) {
        line += `<path transform="translate(${cx} ${cy}) rotate(${Math.atan2(v-y,u-x)*180/Math.PI}) scale(${size})"
          d="M-4 -4 L6 0 -4 4Z" fill="${color}"/>`;
      }
      line = `<g data-id="${id}" opacity="${alpha}">${line}<path d="${path}" stroke="transparent" stroke-width="9"/></g>`;
      if (picked || trace) traces += line;
      else if (strong || visible) lines += line;
      else back += line;
    }

    vertices.forEach(({name,i},n) => {
      if (!showVertices.checked) return;
      const [x,y] = points[n];
      const picked = selected===name || selectedNodes.has(n);
      const lit = litSection(i), visible = frontNodes.has(n);
      const fill = selected===name ? "var(--chosen)" : lit ? sectionColors[i] : "url(#sphere)";
      const radius = selected===name ? 6.7 : picked ? 4.7 : 3.8;
      const node = `<g data-id="${name}"><circle cx="${x}" cy="${y}" r="8" fill="transparent"/>
        <circle cx="${x}" cy="${y}" r="${radius}" fill="${fill}" stroke="var(--page)" stroke-width=".85"/></g>`;
      if (picked || lit || visible) dots += node;
      else back += '<g opacity=".32">'+node+'</g>';
    });
    $("#solid").innerHTML = back+shell+sections+lines+traces+dots;
  }

  shapeButtons.forEach(button => button.onclick = () => {
    shape = button.dataset.shape;
    describe();
    draw();
  });
  $(".reset").onclick = reset;
  $("#detail").onclick = event => {
    const control = event.target.closest("[data-id]");
    if (control) choose(control.dataset.id);
  };
  boundary.onchange = showEdges.onchange = showVertices.onchange = draw;
  scaleInput.oninput = draw;
  scene.addEventListener("wheel", event => {
    const {deltaMode, deltaY} = event;
    if (event.ctrlKey || event.metaKey || !deltaY) return;
    event.preventDefault();
    const unit = deltaMode===WheelEvent.DOM_DELTA_LINE ? 16 :
                 deltaMode===WheelEvent.DOM_DELTA_PAGE ? scene.clientHeight : 1;
    const scale = scaleInput.valueAsNumber;
    scaleInput.valueAsNumber = scale - deltaY*unit/20;
    if (scaleInput.valueAsNumber!==scale) draw();
  }, {passive:false});
  showSections.onchange = () => {
    if (!showSections.checked && isIntermediate(selected)) choose("");
    else { describe(); draw(); }
  };
  diagonals.onchange = () => {
    const e = edges.find(e => e.id===selected);
    if (e?.diagonal && !diagonals.checked) choose("");
    else { describe(); draw(); }
  };

  let pointer = null;
  function hover(target) {
    const item = target?.closest("[data-id]");
    const id = scene.contains(item) ? item.dataset.id : "";
    if (selected !== id) choose(id);
  }
  scene.onpointerdown = event => {
    if (pointer || event.button!==0) return;
    scene.setPointerCapture(event.pointerId);
    pointer = {id:event.pointerId, x:event.clientX, y:event.clientY, start:event.timeStamp};
  };
  scene.onpointermove = event => {
    if (!pointer) {
      if (event.pointerType!=="touch") hover(event.target);
      return;
    }
    if (event.pointerId!==pointer.id) return;
    const dx = event.clientX-pointer.x, dy = event.clientY-pointer.y;
    const threshold = event.pointerType==="touch" ? 12 : 4;
    if (!pointer.moved && Math.hypot(dx,dy)<threshold) return;
    pointer.moved = true;
    pointer.x = event.clientX;
    pointer.y = event.clientY;
    rotate(dx*.012,dy*.012);
  };
  scene.onpointerup = event => {
    if (event.pointerId!==pointer?.id) return;
    const tap = !pointer.moved && event.timeStamp-pointer.start<=650;
    pointer = null;
    // Pointer capture sends the release to the scene even after a drag.
    if (event.pointerType!=="touch" || tap) hover(document.elementFromPoint(event.clientX,event.clientY));
  };
  scene.onpointerleave = event => {
    if (!pointer && event.pointerType!=="touch" && selected) choose("");
  };
  scene.onlostpointercapture = () => { pointer = null; };
  scene.onkeydown = event => {
    const direction = {ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[event.key];
    if (direction) {
      event.preventDefault();
      rotate(direction[0]*.15,direction[1]*.15);
    }
    if (event.key==="PageUp" || event.key==="PageDown") {
      event.preventDefault();
      const step = event.key==="PageUp" ? -1 : 1;
      const next = (choices.indexOf(selected)+step+choices.length)%choices.length;
      choose(choices[next]);
    }
    if (event.key==="Escape") choose("");
    if (event.key==="Home") { event.preventDefault(); reset(); }
  };
  reset();
  host.hidden = false;
})();
